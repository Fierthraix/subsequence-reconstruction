/-!
# Reconstructing words from subsequences with fixed letter counts

An elementary proof of Day, Fleischmann, Manea and Nowotka, Conjecture 24
(arXiv:1904.09125v2, Section 5), and a sharp classification.

* Weave.day24 is the original statement on List Bool.
* Weave.recover handles unequal counts and two strict majorities.
* Weave.exact_threshold characterizes all working pairs of quotas.
* Weave.many_letters gives sufficiency on arbitrary alphabets.

No imports beyond the implicit Lean Init library. Indices start at one.
The table proof is connected in both directions to ordinary List.Sublist.
-/
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

/-! ## Comparison tables and subsequence selection -/

namespace Weave

/-- Entry i,j says that the i-th a precedes the j-th b. Indices start at one. -/
abbrev Grid := Nat → Nat → Prop

/-- Only the rectangle [1,k] × [1,h] is read. -/
def Stair (k h : Nat) (W : Grid) : Prop :=
  ∀ ⦃i j u v : Nat⦄, 1 ≤ u → u ≤ i → i ≤ k → 1 ≤ j → j ≤ v → v ≤ h → W i j → W u v

/-- An increasing choice of m indices out of k. The offsets f(i)-i
are nondecreasing and lie between zero and k-m. -/
structure Pick (k m : Nat) (f : Nat → Nat) : Prop where
  box : ∀ i, 1 ≤ i → i ≤ m → i ≤ f i ∧ f i + m ≤ k+i
  gap : ∀ i j, 1 ≤ i → i ≤ j → j ≤ m → f i + j ≤ f j + i

/-- A balanced subsequence is a submatrix, in the original order. -/
def deck (k h m n : Nat) (W : Grid) : Grid → Prop :=
  fun U => ∃ f g, Pick k m f ∧ Pick h n g ∧
    ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → (U i j ↔ W (f i) (g j))

def Sim (k h m n : Nat) (W V : Grid) : Prop :=
  ∀ f g, Pick k m f → Pick h n g →
    ∃ F G, Pick k m F ∧ Pick h n G ∧
      ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → (W (f i) (g j) ↔ V (F i) (G j))

theorem read_deck {k h m n : Nat} {W V : Grid} (e : ∀ U, deck k h m n W U → deck k h m n V U) :
    Sim k h m n W V := by
  intro f g hf hg
  exact e (fun i j => W (f i) (g j)) ⟨f,g,hf,hg,by intros; rfl⟩

/-- A strict majority of each letter, possibly with different quotas. -/
structure Size (k m : Nat) : Prop where
  fits : m ≤ k
  majority : k < 2*m

/-- Moving across a missing corner exchanges letters and order. -/
def dual (W : Grid) : Grid := fun i j => ¬ W j i

def rev (k h : Nat) (W : Grid) : Grid := fun i j => ¬ W (k+1-i) (h+1-j)

def reflect (k m : Nat) (f : Nat → Nat) (i : Nat) := k+1-f (m+1-i)

variable {k h m n : Nat} {W V : Grid}

theorem Stair.dualize (hw : Stair k h W) : Stair h k (dual W) := by
  intro i j u v hu hui hi hj hjv hv hn hx
  exact hn (hw hj hjv hv hu hui hi hx)

theorem Sim.dualize (s : Sim k h m n W V) : Sim h k n m (dual W) (dual V) := by
  intro g f hg hf
  obtain ⟨F,G,hF,hG,e⟩ := s f g hf hg
  exact ⟨G,F,hG,hF,fun i j hi him hj hjn => not_congr (e j i hj hjn hi him)⟩

theorem Stair.reverse (hw : Stair k h W) : Stair k h (rev k h W) := by
  intro i j u v hu hui hi hj hjv hv hn hx
  exact hn (hw (i := k+1-u) (j := h+1-v) (u := k+1-i) (v := h+1-j)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hx)

theorem Pick.reverse {f : Nat → Nat} (hf : Pick k m f) : Pick k m (reflect k m f) := by
  unfold reflect
  constructor
  · intro i hi him
    have := hf.box (m+1-i) (by omega) (by omega)
    omega
  · intro i j hi hij hj
    have := hf.gap (m+1-j) (m+1-i) (by omega) (by omega) (by omega)
    have h1 := hf.box (m+1-i) (by omega) (by omega)
    have h2 := hf.box (m+1-j) (by omega) (by omega)
    omega

theorem Sim.reverse (s : Sim k h m n W V) : Sim k h m n (rev k h W) (rev k h V) := by
  intro f g hf hg
  obtain ⟨F,G,hF,hG,e⟩ := s _ _ hf.reverse hg.reverse
  refine ⟨_,_,hF.reverse,hG.reverse,?_⟩
  intro i j hi him hj hjn
  have he := e (m+1-i) (n+1-j) (by omega) (by omega) (by omega) (by omega)
  simp only [reflect,show m+1-(m+1-i)=i by omega,show n+1-(n+1-j)=j by omega] at he
  have h1 := hF.box (m+1-i) (by omega) (by omega)
  have h2 := hG.box (n+1-j) (by omega) (by omega)
  unfold rev reflect
  rw [show k+1-(k+1-F (m+1-i))=F (m+1-i) by omega,
      show h+1-(h+1-G (n+1-j))=G (n+1-j) by omega]
  exact not_congr he

def jump (i d e x : Nat) := if x ≤ i then x+d else x+e

theorem pick_jump (i d e : Nat) (hde : d ≤ e) (he : e+m ≤ k) :
    Pick k m (jump i d e) := by
  unfold jump
  constructor
  · intro x hx hxm; split <;> omega
  · intro x y hx hxy hy; split <;> split <;> omega

theorem pick_shift (d : Nat) (hd : d+m ≤ k) : Pick k m (fun x => x+d) := by
  constructor
  · intros; omega
  · intros; omega

/-- A corner visible from the first m rows and last n columns. -/
theorem corner (hv : Stair k h V) (hm : m ≤ k) (hn : n ≤ h) (s : Sim k h m n W V)
    {i j : Nat} (hi : 1 ≤ i) (him : i ≤ m) (hj : h < j+n) (hjh : j ≤ h)
    (hw : W i j) : V i j := by
  obtain ⟨f,g,hf,hg,e⟩ := s _ _ (pick_shift 0 (by omega)) (pick_shift (h-n) (by omega))
  have he := e i (j-(h-n)) hi him (by omega) (by omega)
  rw [Nat.add_zero,show j-(h-n)+(h-n)=j by omega] at he
  have ha := hf.box i hi him
  have hb := hg.box (j-(h-n)) (by omega) (by omega)
  exact hv hi (by omega) (by omega) (by omega) (by omega) hjh (he.mp hw)

end Weave

/-! ## Moving a block inside a rectangle -/

namespace Weave

variable {k h m n i j I J : Nat} {W V : Grid}

/-- Positive discrepancy. A discrepancy with the opposite sign is allowed. -/
def plus (W V : Grid) (i j : Nat) : Prop := W i j ∧ ¬ V i j

/-- Two corners enclosing a rectangle without other positive discrepancies.
The far corner may lie just beyond both words. -/
structure Window (k h m n : Nat) (W V : Grid) (i j I J : Nat) : Prop where
  row : 1 ≤ i ∧ i+m ≤ k
  col : 1 ≤ j ∧ j+n ≤ h
  large : m < I ∧ n < J
  first : plus W V i j
  last : (I ≤ k ∧ J ≤ h ∧ plus W V I J) ∨ (I = k+1 ∧ J = h+1)
  free : ∀ u v, i ≤ u → u < I → j ≤ v → v < J → i+j < u+v → ¬ plus W V u v

theorem switch {i j : Nat} : plus (dual V) (dual W) j i ↔ plus W V i j := by
  unfold plus dual
  exact ⟨fun ⟨p,q⟩ => ⟨Classical.byContradiction q,p⟩,fun ⟨p,q⟩ => ⟨q,fun hn => hn p⟩⟩

theorem Window.flip (d : Window k h m n W V i j I J) :
    Window h k n m (dual V) (dual W) j i J I := by
  refine ⟨d.col,d.row,⟨d.large.2,d.large.1⟩,switch.mpr d.first,?_,?_⟩
  · rcases d.last with ⟨hk,hh,hp⟩|⟨hk,hh⟩
    · exact Or.inl ⟨hh,hk,switch.mpr hp⟩
    · exact Or.inr ⟨hh,hk⟩
  · intro v u hj hj' hi hi' hd hp
    exact d.free u v hi hi' hj hj' (by omega) (switch.mp hp)

theorem Window.bounds (d : Window k h m n W V i j I J) : I ≤ k+1 ∧ J ≤ h+1 := by
  rcases d.last with ⟨_,_,_⟩|⟨_,_⟩ <;> omega

/-- Select r consecutive columns starting at j and the final h-J+1 columns.
The unused quota is filled without disturbing either block. -/
theorem columns (b : Size h n) (hj : 1 ≤ j ∧ j+n ≤ h)
    (hJ : n < J) (hh : J ≤ h+1) (r : Nat) (hr : 1 ≤ r) (hr' : r ≤ J-n) :
    ∃ (g : Nat → Nat) (l t : Nat), Pick h n g ∧ 1 ≤ l ∧ l ≤ t ∧ t ≤ n ∧ t+1 = l+r ∧
      g l = j ∧ g t = j+r-1 ∧ (J ≤ h → g (J+n-h) = J) := by
  obtain ⟨hn,hb⟩ := b
  let l := min j (J+n-h-r)
  let t := l+r-1
  have hl : 1 ≤ l ∧ l ≤ j ∧ l+r ≤ J+n-h ∧ j-l ≤ h-n := by
    unfold l; omega
  have ht : l ≤ t ∧ t ≤ n := by unfold t; omega
  refine ⟨_,l,t,pick_jump t (j-l) (h-n) hl.2.2.2 (by omega),hl.1,ht.1,ht.2,
    by unfold t; omega,?_,?_,?_⟩
  · rw [jump,if_pos ht.1]; omega
  · rw [jump,if_pos (Nat.le_refl _)]; unfold t; omega
  · intro htop
    rw [jump,if_neg (show ¬ J+n-h ≤ t by unfold t; omega)]
    omega

/-- The last selected row in the second word is strictly before I. -/
theorem ceiling (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (d : Window k h m n W V i j I J) {g f z : Nat → Nat}
    (hf : Pick k m f) (hz : Pick h n z) (hg : J ≤ h → g (J+n-h) = J)
    (e : ∀ u v, 1 ≤ u → u ≤ m → 1 ≤ v → v ≤ n →
      (W (jump i 0 (I-m-1) u) (g v) ↔ V (f u) (z v))) : f m < I := by
  obtain ⟨hi,hi'⟩ := d.row
  obtain ⟨hiI,hjJ⟩ := d.large
  have hk := a.majority
  have hh := b.majority
  have hf' := hf.box m (by omega) (Nat.le_refl _)
  rcases d.last with ⟨hI,hJ,hp,hn⟩|⟨hI,_⟩
  · have hx := e m (J+n-h) (by omega) (Nat.le_refl _) (by omega) (by omega)
    rw [jump,if_neg (show ¬ m ≤ i by omega),hg hJ] at hx
    have hy := hx.mp (hw (by omega) (by omega) hI (by omega) (Nat.le_refl _) hJ hp)
    have hz' := hz.box (J+n-h) (by omega) (by omega)
    exact Nat.lt_of_not_ge fun hge =>
      hn (hv (by omega) hge (by omega) (by omega) (by omega) hJ hy)
  · omega

/-- The four runs of the probe consist of i copies of a, r copies of b,
m-i copies of a and h-J+1 copies of b. The intermediate b block must
move at least one place forward in the second word. -/
theorem advance (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (s : Sim k h m n W V) (d : Window k h m n W V i j I J)
    (r : Nat) (hr : 1 ≤ r) (hr' : r ≤ J-n) (prev : ¬ W (i+I-m) (j+r-1)) :
    ¬ V (i+I-m) (j+r) := by
  obtain ⟨hi,hi'⟩ := d.row
  obtain ⟨hj,hj'⟩ := d.col
  obtain ⟨hiI,hjJ⟩ := d.large
  obtain ⟨hI,hJ⟩ := d.bounds
  have hk := a.majority
  have hh := b.majority
  obtain ⟨g,l,t,hg,hl,hlt,ht,htl,hgl,hgt,hgj⟩ := columns b d.col hjJ hJ r hr hr'
  obtain ⟨f,z,hf,hz,e⟩ := s _ g (pick_jump i 0 (I-m-1) (by omega) (by omega)) hg
  have hend := ceiling a b hw hv d hf hz hgj e
  have hx := e i l hi (by omega) hl (by omega)
  rw [jump,if_pos (Nat.le_refl _),Nat.add_zero,hgl] at hx
  have hfi := hf.box i hi (by omega)
  have hzl := hz.box l hl (by omega)
  have hc : j < z l := Nat.lt_of_not_ge fun hle =>
    d.first.2 (hv hi hfi.1 (by omega) (by omega) hle (by omega) (hx.mp d.first.1))
  have hy := e (i+1) t (by omega) (by omega) (by omega) ht
  rw [jump,if_neg (show ¬ i+1 ≤ i by omega),show i+1+(I-m-1)=i+I-m by omega,hgt] at hy
  have hf' := hf.gap (i+1) m (by omega) (by omega) (Nat.le_refl _)
  have hf'' := hf.box (i+1) (by omega) (by omega)
  have hz' := hz.gap l t hl hlt ht
  have hz'' := hz.box t (by omega) ht
  intro h
  exact prev (hy.mpr (hv (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) h))

end Weave

/-! ## Reconstruction from ordered submatrices -/

namespace Weave

variable {k h m n i j I J : Nat} {W V : Grid}

/-- Push a negative entry horizontally across the empty rectangle. -/
theorem push (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (s : Sim k h m n W V) (d : Window k h m n W V i j I J)
    (r : Nat) (hr : r ≤ J-n) : ¬ W (i+I-m) (j+r) ∧ ¬ V (i+I-m) (j+r) := by
  have hi := d.row
  have hj := d.col
  have hb := d.bounds
  have hl := d.large
  have ha := a.majority
  have hc := b.majority
  induction r with
  | zero =>
    have hneg : ¬ V (i+I-m) (j+0) := fun p =>
      d.first.2 (hv (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) p)
    exact ⟨fun p => d.free _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) ⟨p,hneg⟩,hneg⟩
  | succ r ih =>
    have hneg := advance a b hw hv s d (r+1) (by omega) hr
      (by rw [show j+(r+1)-1=j+r by omega]; exact (ih (by omega)).1)
    exact ⟨fun p => d.free _ _ (by omega) (by omega) (by omega) (by omega)
      (by omega) ⟨p,hneg⟩,hneg⟩

/-- Applying the same argument vertically forces the opposite value at
exactly the same entry. -/
theorem impossible (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (s : Sim k h m n W V) (t : Sim k h m n V W) (d : Window k h m n W V i j I J) :
    False := by
  have hx := (push a b hw hv s d (J-n) (Nat.le_refl _)).2
  have hy := (push b a hv.dualize hw.dualize t.dualize d.flip (I-m) (Nat.le_refl _)).1
  have hl := d.large
  rw [show j+(J-n)=j+J-n by omega] at hx
  rw [show i+(I-m)=i+I-m by omega] at hy
  exact hy hx

theorem localize (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (s : Sim k h m n W V) (t : Sim k h m n V W)
    (hi : 1 ≤ i) (hi' : i ≤ k) (hj : 1 ≤ j) (hj' : j ≤ h) (p : plus W V i j) :
    (i+m ≤ k ∧ j+n ≤ h) ∨ (m < i ∧ n < j) := by
  have hx : i ≤ m → h < j+n → False :=
    fun h1 h2 => p.2 (corner hv a.fits b.fits s hi h1 h2 hj' p.1)
  have hy : j ≤ n → k < i+m → False :=
    fun h1 h2 => (switch.mpr p).2 (corner hw.dualize b.fits a.fits t.dualize hj h1 h2 hi' (switch.mpr p).1)
  have hk := a.majority
  have hh := b.majority
  by_cases e : i ≤ m
  · have h1 : j+n ≤ h := Nat.le_of_not_gt (hx e)
    exact Or.inl ⟨Nat.le_of_not_gt (hy (by omega)),h1⟩
  · by_cases e' : j ≤ n
    · have h1 : i+m ≤ k := Nat.le_of_not_gt (hy e')
      omega
    exact Or.inr ⟨by omega,by omega⟩

/-- Minimize a natural-valued score over a nonempty collection of cells. -/
theorem least (P : Nat → Nat → Prop) (score : Nat → Nat → Nat) (hp : ∃ i j, P i j) :
    ∃ i j, P i j ∧ ∀ u v, P u v → score i j ≤ score u v := by
  have aux (d : Nat) (ex : ∃ i j, P i j ∧ score i j ≤ d) :
      ∃ i j, P i j ∧ ∀ u v, P u v → score i j ≤ score u v := by
    induction d with
    | zero =>
      obtain ⟨i,j,h,e⟩ := ex
      exact ⟨i,j,h,fun u v _ => by omega⟩
    | succ d ih =>
      by_cases he : ∃ i j, P i j ∧ score i j ≤ d
      · exact ih he
      obtain ⟨i,j,h,e⟩ := ex
      refine ⟨i,j,h,?_⟩
      intro u v huv
      have : ¬ score u v ≤ d := fun hx => he ⟨u,v,huv,hx⟩
      omega
  obtain ⟨i,j,hp⟩ := hp
  exact aux (score i j) ⟨i,j,hp,Nat.le_refl _⟩

/-- Use the last low positive discrepancy and first high one. The
sentinel eliminates a separate propagation argument when no high one exists. -/
theorem no_low (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (s : Sim k h m n W V) (t : Sim k h m n V W)
    (hi : 1 ≤ i) (hi' : i+m ≤ k) (hj : 1 ≤ j) (hj' : j+n ≤ h) (hp : plus W V i j) :
    False := by
  let L := fun u v => 1 ≤ u ∧ u+m ≤ k ∧ 1 ≤ v ∧ v+n ≤ h ∧ plus W V u v
  let H := fun u v => m < u ∧ n < v ∧
    ((u ≤ k ∧ v ≤ h ∧ plus W V u v) ∨ (u = k+1 ∧ v = h+1))
  have hm := a.fits
  have hn := b.fits
  obtain ⟨x,y,⟨hx,hx',hy,hy',p⟩,low⟩ :=
    least L (fun u v => k+h-(u+v)) ⟨i,j,hi,hi',hj,hj',hp⟩
  obtain ⟨u,v,⟨hu,hv',q⟩,high⟩ :=
    least H (fun u v => u+v) ⟨k+1,h+1,by omega,by omega,Or.inr ⟨rfl,rfl⟩⟩
  apply impossible a b hw hv s t (i := x) (j := y) (I := u) (J := v)
  refine ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hu,hv'⟩,p,q,?_⟩
  intro c d hc hc' hd hd' hn' he
  have hc1 : 1 ≤ c := by omega
  have hd1 : 1 ≤ d := by omega
  have hc2 : c ≤ k := by rcases q with ⟨_,_,_⟩|⟨_,_⟩ <;> omega
  have hd2 : d ≤ h := by rcases q with ⟨_,_,_⟩|⟨_,_⟩ <;> omega
  rcases localize a b hw hv s t hc1 hc2 hd1 hd2 he with ⟨hl,hr⟩|⟨hl,hr⟩
  · have := low c d ⟨hc1,hl,hd1,hr,he⟩
    omega
  · have := high c d ⟨hl,hr,Or.inl ⟨hc2,hd2,he⟩⟩
    omega

theorem agree (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (s : Sim k h m n W V) (t : Sim k h m n V W)
    (hi : 1 ≤ i) (hi' : i ≤ k) (hj : 1 ≤ j) (hj' : j ≤ h) (p : W i j) : V i j := by
  apply Classical.byContradiction
  intro q
  rcases localize a b hw hv s t hi hi' hj hj' ⟨p,q⟩ with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact no_low a b hw hv s t hi hl hj hr ⟨p,q⟩
  · apply no_low a b hv.reverse hw.reverse t.reverse s.reverse
      (i := k+1-i) (j := h+1-j) (by omega) (by omega) (by omega) (by omega)
    unfold plus rev
    rw [show k+1-(k+1-i)=i by omega,show h+1-(h+1-j)=j by omega]
    exact ⟨q,fun hn => hn p⟩

theorem reconstruct (a : Size k m) (b : Size h n) (hw : Stair k h W) (hv : Stair k h V)
    (e : deck k h m n W = deck k h m n V) :
    ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ h → (W i j ↔ V i j) := by
  have s := read_deck (k:=k) (h:=h) (m:=m) (n:=n) (W:=W) (V:=V) (by rw [e]; intros; assumption)
  have t := read_deck (k:=k) (h:=h) (m:=m) (n:=n) (W:=V) (V:=W) (by rw [e]; intros; assumption)
  intro i j hi hi' hj hj'
  exact ⟨agree a b hw hv s t hi hi' hj hj',agree a b hv hw t s hi hi' hj hj'⟩

theorem conjecture24 (hk : 1 ≤ k) (hw : Stair k k W) (hv : Stair k k V)
    (e : deck k k (k/2+1) (k/2+1) W = deck k k (k/2+1) (k/2+1) V) :
    ∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → (W i j ↔ V i j) :=
  reconstruct ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hw hv e

end Weave

/-! ## From literal words to comparison tables -/

namespace Weave
open List

abbrev Word := List Bool

/-- The comparison table of a literal list. The first appearance of a
letter contributes one row or one column. -/
def grid : Word → Grid
  | [] => fun _ _ => False
  | false :: w => fun i j => i = 1 ∨ grid w (i-1) j
  | true :: w => fun i j => j ≠ 1 ∧ grid w i (j-1)

theorem ordered (w : Word) : Stair (w.count false) (w.count true) (grid w) := by
  induction w with
  | nil =>
    intro i j u v hu hui hi
    simp at hi
    omega
  | cons x w ih =>
    cases x
    · intro i j u v hu hui hi hj hjv hv p
      simp only [grid] at p ⊢
      simp at hi hv
      by_cases e : u = 1
      · exact Or.inl e
      exact Or.inr (ih (by omega) (by omega) (by omega) hj hjv hv
        (p.resolve_left (by omega)))
    · intro i j u v hu hui hi hj hjv hv p
      simp only [grid] at p ⊢
      simp at hi hv
      have := p.1
      exact ⟨by omega, ih hu hui hi (by omega) (by omega) (by omega) p.2⟩

theorem unique_word (w v : Word) (a : w.count false = v.count false)
    (b : w.count true = v.count true)
    (e : ∀ i j, 1 ≤ i → i ≤ w.count false → 1 ≤ j → j ≤ w.count true →
      (grid w i j ↔ grid v i j)) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons y v => cases y <;> simp at a b
  | cons x w ih =>
    cases v with
    | nil => cases x <;> simp at a b
    | cons y v =>
      cases x <;> cases y <;> simp at a b
      · apply congrArg (List.cons false)
        apply ih v a b
        intro i j hi hi' hj hj'
        simpa [grid,show i ≠ 0 by omega] using e (i+1) j (by omega)
          (by simp; omega) hj (by simpa using hj')
      · have he := e 1 1 (by decide) (by simp) (by decide) (by rw [List.count_cons_of_ne (by decide : false ≠ true),b]; omega)
        simp [grid] at he
      · have he := e 1 1 (by decide) (by rw [List.count_cons_of_ne (by decide : true ≠ false),a]; omega) (by decide) (by simp)
        simp [grid] at he
      · apply congrArg (List.cons true)
        apply ih v a b
        intro i j hi hi' hj hj'
        simpa [grid,show j ≠ 0 by omega] using e i (j+1) hi (by simpa using hi')
          (by omega) (by simp; omega)

variable {k m : Nat} {f : Nat → Nat}

def skip (f : Nat → Nat) (i : Nat) := f i + 1
def takeFirst (f : Nat → Nat) (i : Nat) := if i = 1 then 1 else f (i-1) + 1

theorem Pick.omit (hf : Pick k m f) : Pick (k+1) m (skip f) := by
  unfold skip
  constructor
  · intro i hi him
    have := hf.box i hi him
    omega
  · intro i j hi hij hj
    have := hf.gap i j hi hij hj
    omega

theorem Pick.insert (hf : Pick k m f) (h : m ≤ k) :
    Pick (k+1) (m+1) (takeFirst f) := by
  unfold takeFirst
  constructor
  · intro i hi him
    split
    · omega
    have := hf.box (i-1) (by omega) (by omega)
    omega
  · intro i j hi hij hj
    by_cases e : j = 1
    · have : i = 1 := by omega
      subst i j; omega
    have h1 := hf.box (j-1) (by omega) (by omega)
    rw [if_neg e]
    split
    · omega
    have := hf.gap (i-1) (j-1) (by omega) (by omega) (by omega)
    omega

theorem Pick.remove (hf : Pick (k+1) m f) (e : ¬ (1 ≤ m ∧ f 1 = 1)) :
    Pick k m (fun i => f i - 1) := by
  constructor
  · intro i hi him
    have := hf.box i hi him
    have := hf.box 1 (by omega) (by omega)
    have := hf.gap 1 i (by omega) hi him
    omega
  · intro i j hi hij hj
    have ha := hf.box i hi (by omega)
    have hb := hf.box j (by omega) hj
    have := hf.gap i j hi hij hj
    omega

theorem Pick.tail (hf : Pick (k+1) (m+1) f) :
    Pick k m (fun i => f (i+1) - 1) := by
  constructor
  · intro i hi him
    have := hf.box (i+1) (by omega) (by omega)
    omega
  · intro i j hi hij hj
    have ha := hf.box (i+1) (by omega) (by omega)
    have hb := hf.box (j+1) (by omega) (by omega)
    have := hf.gap (i+1) (j+1) (by omega) (by omega) (by omega)
    omega

theorem Pick.fits (hf : Pick k m f) : m ≤ k := by
  by_cases hm : 1 ≤ m
  · have := hf.box 1 (by decide) hm
    omega
  omega

theorem Pick.later (hf : Pick k m f) (e : ¬ (1 ≤ m ∧ f 1 = 1)) (i : Nat)
    (hi : 1 ≤ i) (him : i ≤ m) : f i ≠ 1 := by
  have := hf.box i hi him
  have := hf.box 1 (by omega) (by omega)
  have := hf.gap 1 i (by omega) hi him
  omega

end Weave

/-! ## Deletion in both models and the original conjecture -/

namespace Weave
open List

/-- Every actual subsequence gives one ordered submatrix. -/
theorem sub_to_minor {w u : Word} (h : u <+ w) :
    deck (w.count false) (w.count true) (u.count false) (u.count true) (grid w) (grid u) := by
  induction h with
  | slnil =>
    refine ⟨id,id,?_,?_,?_⟩
    · constructor <;> intros <;> simp_all
    · constructor <;> intros <;> simp_all
    · simp
  | cons x h ih =>
    obtain ⟨f,g,hf,hg,e⟩ := ih
    cases x
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : false ≠ true)]
      refine ⟨_,_,hf.omit,hg,?_⟩
      intro i j hi hi' hj hj'
      have := hf.box i hi hi'
      simpa [grid,skip,show f i ≠ 0 by omega] using e i j hi hi' hj hj'
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : true ≠ false)]
      refine ⟨_,_,hf,hg.omit,?_⟩
      intro i j hi hi' hj hj'
      have := hg.box j hj hj'
      simpa [grid,skip,show g j ≠ 0 by omega] using e i j hi hi' hj hj'
  | cons₂ x h ih =>
    obtain ⟨f,g,hf,hg,e⟩ := ih
    cases x
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : false ≠ true)]
      refine ⟨_,_,hf.insert hf.fits,hg,?_⟩
      intro i j hi hi' hj hj'
      by_cases hx : i = 1
      · simp [grid,takeFirst,hx]
      have := hf.box (i-1) (by omega) (by omega)
      simpa [grid,takeFirst,hx,show f (i-1) ≠ 0 by omega] using
        e (i-1) j (by omega) (by omega) hj hj'
    · simp only [List.count_cons_self,List.count_cons_of_ne (by decide : true ≠ false)]
      refine ⟨_,_,hf,hg.insert hg.fits,?_⟩
      intro i j hi hi' hj hj'
      by_cases hx : j = 1
      · simp [grid,takeFirst,hx]
      have := hg.box (j-1) (by omega) (by omega)
      simpa [grid,takeFirst,hx,show g (j-1) ≠ 0 by omega] using
        e i (j-1) hi hi' (by omega) (by omega)

/-- Conversely, every ordered submatrix comes from deleting letters. -/
theorem minor_to_sub (w : Word) {m n : Nat} {f g : Nat → Nat}
    (hf : Pick (w.count false) m f) (hg : Pick (w.count true) n g) :
    ∃ u : Word, u <+ w ∧ u.count false = m ∧ u.count true = n ∧
      ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → (grid u i j ↔ grid w (f i) (g j)) := by
  induction w generalizing m n f g with
  | nil =>
    have hm := hf.fits
    have hn := hg.fits
    simp at hm hn
    subst m n
    exact ⟨[],.slnil,rfl,rfl,fun i _ hi hi' => by omega⟩
  | cons x w ih =>
    cases x
    · simp at hf hg
      by_cases q : 1 ≤ m ∧ f 1 = 1
      · cases m with
        | zero => omega
        | succ m =>
          obtain ⟨u,hu,ha,hb,e⟩ := ih hf.tail hg
          refine ⟨false :: u,hu.cons₂ false,by simp [ha],by simp [hb],?_⟩
          intro i j hi hi' hj hj'
          by_cases h1 : i = 1
          · simp [grid,h1,q.2]
          have := hf.box i hi hi'
          simpa [grid,h1,show f i ≠ 1 by omega,show i-1+1=i by omega] using
            e (i-1) j (by omega) (by omega) hj hj'
      · obtain ⟨u,hu,ha,hb,e⟩ := ih (hf.remove q) hg
        refine ⟨u,hu.cons false,ha,hb,?_⟩
        intro i j hi hi' hj hj'
        simpa [grid,hf.later q i hi hi'] using e i j hi hi' hj hj'
    · simp at hf hg
      by_cases q : 1 ≤ n ∧ g 1 = 1
      · cases n with
        | zero => omega
        | succ n =>
          obtain ⟨u,hu,ha,hb,e⟩ := ih hf hg.tail
          refine ⟨true :: u,hu.cons₂ true,by simp [ha],by simp [hb],?_⟩
          intro i j hi hi' hj hj'
          by_cases h1 : j = 1
          · simp [grid,h1,q.2]
          have := hg.box j hj hj'
          simpa [grid,h1,show g j ≠ 1 by omega,show j-1+1=j by omega] using
            e i (j-1) hi hi' (by omega) (by omega)
      · obtain ⟨u,hu,ha,hb,e⟩ := ih hf (hg.remove q)
        refine ⟨u,hu.cons true,ha,hb,?_⟩
        intro i j hi hi' hj hj'
        simpa [grid,hg.later q j hj hj'] using e i j hi hi' hj hj'

/-- Equality means membership agrees for every test word, with no multiplicities. -/
def language (w : Word) (m n : Nat) (u : Word) : Prop :=
  u.count false = m ∧ u.count true = n ∧ u <+ w

theorem translate (w : Word) (m n : Nat) (U : Grid) :
    deck (w.count false) (w.count true) m n (grid w) U ↔
    ∃ u, language w m n u ∧ ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      (U i j ↔ grid u i j) := by
  constructor
  · rintro ⟨f,g,hf,hg,e⟩
    obtain ⟨u,hu,ha,hb,d⟩ := minor_to_sub w hf hg
    refine ⟨u,⟨ha,hb,hu⟩,?_⟩
    intro i j hi hi' hj hj'
    exact (e i j hi hi' hj hj').trans (d i j hi hi' hj hj').symm
  · rintro ⟨u,⟨rfl,rfl,hu⟩,d⟩
    obtain ⟨f,g,hf,hg,e⟩ := sub_to_minor hu
    refine ⟨f,g,hf,hg,?_⟩
    intro i j hi hi' hj hj'
    exact (d i j hi hi' hj hj').trans (e i j hi hi' hj hj')

theorem recover (w v : Word) (m n : Nat)
    (a : w.count false = v.count false) (b : w.count true = v.count true)
    (c : m ≤ w.count false) (d : n ≤ w.count true)
    (p : w.count false < 2*m) (q : w.count true < 2*n)
    (e : ∀ u, language w m n u ↔ language v m n u) : w = v := by
  have hv := ordered v
  rw [← a,← b] at hv
  apply unique_word w v a b
  apply reconstruct (m:=m) (n:=n) ⟨c,p⟩ ⟨d,q⟩ (ordered w) hv
  funext U
  apply propext
  have he : language w m n = language v m n := funext fun u => propext (e u)
  have hh := translate v m n U
  rw [← a,← b] at hh
  rw [translate,hh,he]

/-- Day, Fleischmann, Manea and Nowotka, Conjecture 24, directly on lists.
For odd k the queried length is k+1, and for even k it is k+2. -/
theorem day24 (k : Nat) (w v : List Bool)
    (wa : w.count false = k) (wb : w.count true = k)
    (va : v.count false = k) (vb : v.count true = k)
    (e : ∀ u : List Bool, u.count false = k/2+1 → u.count true = k/2+1 →
      (u <+ w ↔ u <+ v)) : w = v := by
  by_cases h : k = 0
  · exact unique_word w v (wa.trans va.symm) (wb.trans vb.symm)
      (fun _ _ _ _ _ _ => by omega)
  apply recover w v (k/2+1) (k/2+1) (wa.trans va.symm) (wb.trans vb.symm)
    (by omega) (by omega) (by omega) (by omega)
  intro u
  exact ⟨fun ⟨ha,hb,hc⟩ => ⟨ha,hb,(e u ha hb).mp hc⟩,
         fun ⟨ha,hb,hc⟩ => ⟨ha,hb,(e u ha hb).mpr hc⟩⟩

end Weave

/-! ## The sharp boundary, including zero quotas -/

namespace Weave
open List

variable {k h m n : Nat} {W V : Grid}

/-- Sharp reconstruction region for positive counts. -/
def Enough (k h m n : Nat) : Prop :=
  (k < 2*m ∧ h < 2*n) ∨ (k ≤ 2*m ∧ n = h) ∨ (h ≤ 2*n ∧ m = k)

def Valid (k h m n : Nat) : Prop :=
  ∀ w v : Word, w.count false = k → w.count true = h →
    v.count false = k → v.count true = h →
    (∀ u, language w m n u ↔ language v m n u) → w = v

/-- If one letter is retained in full, the two visible corners cover
the grid as soon as half the other letter is retained. -/
theorem half_full (hw : Stair k h W) (hv : Stair k h V) (hm : m ≤ k) (hn : n ≤ h)
    (s : Sim k h m n W V) (t : Sim k h m n V W)
    (c : (k ≤ 2*m ∧ n = h) ∨ (h ≤ 2*n ∧ m = k))
    (i j : Nat) (hi : 1 ≤ i) (hi' : i ≤ k) (hj : 1 ≤ j) (hj' : j ≤ h)
    (p : W i j) : V i j := by
  have hcases : (i ≤ m ∧ h < j+n) ∨ (j ≤ n ∧ k < i+m) := by omega
  rcases hcases with ⟨a,b⟩|⟨a,b⟩
  · exact corner hv hm hn s hi a b hj' p
  · exact Classical.byContradiction fun q =>
      corner hw.dualize hn hm t.dualize hj a b hi' q p

theorem sufficient (hm : m ≤ k) (hn : n ≤ h) (c : Enough k h m n) :
    Valid k h m n := by
  intro w v wa wb va vb e
  rcases c with maj | bd
  · exact recover w v m n (wa.trans va.symm) (wb.trans vb.symm)
      (by omega) (by omega) (by omega) (by omega) e
  have hw := ordered w
  have hv := ordered v
  rw [wa,wb] at hw
  rw [va,vb] at hv
  have he : language w m n = language v m n := funext fun u => propext (e u)
  have he' (U : Grid) : deck k h m n (grid w) U ↔ deck k h m n (grid v) U := by
    have f := translate w m n U
    have g := translate v m n U
    rw [wa,wb,he] at f
    rw [va,vb] at g
    exact f.trans g.symm
  have s : Sim k h m n (grid w) (grid v) := read_deck fun U => (he' U).mp
  have t : Sim k h m n (grid v) (grid w) := read_deck fun U => (he' U).mpr
  apply unique_word w v (wa.trans va.symm) (wb.trans vb.symm)
  rw [wa,wb]
  intro i j hi hi' hj hj'
  exact ⟨half_full hw hv hm hn s t bd i j hi hi' hj hj',
         half_full hv hw hm hn t s bd i j hi hi' hj hj'⟩

/-- A successful simulation on grids transfers actual sublists. -/
theorem send (w v : Word) (wa : w.count false = k) (wb : w.count true = h)
    (va : v.count false = k) (vb : v.count true = h) (s : Sim k h m n (grid w) (grid v))
    (u : Word) (hu : language w m n u) : language v m n u := by
  obtain ⟨ua,ub,hu⟩ := hu
  have d := sub_to_minor hu
  rw [wa,wb,ua,ub] at d
  obtain ⟨f,g,hf,hg,e⟩ := d
  obtain ⟨F,G,hF,hG,e'⟩ := s f g hf hg
  rw [← va] at hF
  rw [← vb] at hG
  obtain ⟨t,ht,ta,tb,d⟩ := minor_to_sub v hF hG
  have eq : u = t := by
    apply unique_word u t (ua.trans ta.symm) (ub.trans tb.symm)
    rw [ua,ub]
    intro i j hi hi' hj hj'
    exact (e i j hi hi' hj hj').trans
      ((e' i j hi hi' hj hj').trans (d i j hi hi' hj hj').symm)
  exact ⟨ua,ub,eq.symm ▸ ht⟩

/-- Put the first b after exactly x copies of a and all other b's at the end. -/
def splitWord (k h x : Nat) : Word :=
  replicate x false ++ true :: (replicate (k-x) false ++ replicate (h-1) true)

theorem split_counts (x : Nat) (hx : x ≤ k) (hh : 1 ≤ h) :
    (splitWord k h x).count false = k ∧ (splitWord k h x).count true = h := by
  simp [splitWord,List.count_replicate]
  omega

theorem front (x : Nat) (w : Word) (i j : Nat) (hi : 1 ≤ i) :
    grid (replicate x false ++ w) i j ↔ i ≤ x ∨ grid w (i-x) j := by
  induction x generalizing i with
  | zero => simp [show i ≠ 0 by omega]
  | succ x ih =>
    simp only [replicate_succ,cons_append,grid]
    by_cases he : i = 1
    · simp [he]
    rw [ih (i-1) (by omega),show i-1-x=i-(x+1) by omega]
    have h : i-1 ≤ x ↔ i ≤ x+1 := by omega
    simp [he,h]

theorem split_grid (k h x i j : Nat) (hi : 1 ≤ i) (hi' : i ≤ k) (hj : 1 ≤ j) :
    grid (splitWord k h x) i j ↔ i ≤ x ∨ 1 < j := by
  rw [splitWord,front _ _ _ _ hi]
  simp only [grid]
  by_cases he : i ≤ x
  · simp [he]
  rw [front _ _ _ _ (by omega)]
  have ha : i-x ≤ k-x := by omega
  simp only [ha,true_or,and_true]
  omega

/-- The row selection takes early copies from the front and late
copies from the back of the target. -/
theorem slide (hm : m ≤ k) (hn : n ≤ h) (x y : Nat) (hy : y+m ≤ k)
    (hy' : m ≤ y+1) (extra : m ≤ y ∨ n < h) :
    Sim k h m n (grid (splitWord k h x)) (grid (splitWord k h y)) := by
  intro f g hf hg
  by_cases allEarly : m ≤ y ∨ x < f m
  · let F := fun i => if f i ≤ x then i else i+(k-m)
    have hs : Pick k m F := by
      unfold F
      constructor
      · intros; split <;> omega
      · intro i j hi hij hj
        have := hf.gap i j hi hij hj
        split <;> split <;> omega
    refine ⟨F,g,hs,hg,?_⟩
    intro i j hi hi' hj hj'
    have h1 := hf.box i hi hi'
    have h2 := hs.box i hi hi'
    have h3 := hg.box j hj hj'
    rw [split_grid _ _ _ _ _ (by omega) (by omega) (by omega),
        split_grid _ _ _ _ _ (by omega) (by omega) (by omega)]
    by_cases he : i = m
    · subst i; unfold F; split <;> omega
    unfold F; split <;> omega
  · have hhn : n < h := by omega
    refine ⟨f,_,hf,pick_shift 1 (by omega),?_⟩
    intro i j hi hi' hj hj'
    have h1 := hf.box i hi hi'
    have h2 := hf.gap i m hi hi' (Nat.le_refl _)
    have h3 := hg.box j hj hj'
    rw [split_grid _ _ _ _ _ (by omega) (by omega) (by omega),
        split_grid _ _ _ _ _ (by omega) (by omega) (by omega)]
    omega

theorem obstruction (hk : 1 ≤ k) (hh : 1 ≤ h) (hm : m ≤ k) (hn : n ≤ h)
    (bad : 2*m < k ∨ (2*m = k ∧ n < h)) : ¬ Valid k h m n := by
  let x := if 2*m < k then m else m-1
  have h1 : x+1+m ≤ k ∧ m ≤ x+1 ∧ (m ≤ x ∨ n < h) := by
    unfold x; split <;> omega
  have h2 := split_counts (k:=k) x (by omega) hh
  have h3 := split_counts (k:=k) (x+1) (by omega) hh
  have s := slide hm hn x (x+1) (by omega) (by omega) (by omega)
  have t := slide hm hn (x+1) x (by omega) (by omega) h1.2.2
  intro hv
  have eq := hv _ _ h2.1 h2.2 h3.1 h3.2 (fun u =>
    ⟨send _ _ h2.1 h2.2 h3.1 h3.2 s u,send _ _ h3.1 h3.2 h2.1 h2.2 t u⟩)
  have e := split_grid k h x (x+1) 1 (by omega) (by omega) (by omega)
  rw [eq,split_grid k h (x+1) (x+1) 1 (by omega) (by omega) (by omega)] at e
  omega

def invert (w : Word) := w.map (!·)

theorem invert_invert (w : Word) : invert (invert w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih => change List.cons (!(!x)) (invert (invert w)) = x :: w; rw [ih,Bool.not_not]

theorem invert_count (w : Word) (x : Bool) : (invert w).count x = w.count (!x) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    change (List.cons (!y) (invert w)).count x = _
    cases x <;> cases y <;> simp_all

theorem invert_lang (w u : Word) (m n : Nat) :
    language (invert w) m n u ↔ language w n m (invert u) := by
  unfold language
  rw [invert_count,invert_count]
  have eq : u <+ invert w ↔ invert u <+ w := by
    constructor
    · intro h
      have : invert u <+ invert (invert w) := h.map _
      rwa [invert_invert] at this
    · intro h
      have : invert (invert u) <+ invert w := h.map _
      rwa [invert_invert] at this
  simp only [eq,Bool.not_true,Bool.not_false]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩

theorem Valid.swap (c : Valid k h m n) : Valid h k n m := by
  intro w v wa wb va vb e
  have he : invert w = invert v := by
    apply c _ _ (by rw [invert_count];exact wb) (by rw [invert_count];exact wa)
      (by rw [invert_count];exact vb) (by rw [invert_count];exact va)
    intro u
    rw [invert_lang,invert_lang]
    exact e (invert u)
  have := congrArg invert he
  rwa [invert_invert,invert_invert] at this

theorem exact_threshold (hk : 1 ≤ k) (hh : 1 ≤ h) (hm : m ≤ k) (hn : n ≤ h) :
    Valid k h m n ↔ Enough k h m n := by
  refine ⟨?_,sufficient hm hn⟩
  intro c
  have ax : ¬ (2*m < k ∨ (2*m = k ∧ n < h)) := fun x => obstruction hk hh hm hn x c
  have bx : ¬ (2*n < h ∨ (2*n = h ∧ m < k)) := fun x => obstruction hh hk hn hm x c.swap
  unfold Enough
  omega

end Weave

/-! ## Extension to arbitrary alphabets -/

namespace Weave
open List

variable {α : Type} [DecidableEq α]

/-- Equality of sets of subwords with a prescribed count of each letter. -/
def sameData (w v : List α) (q : α → Nat) : Prop :=
  ∀ u : List α, (∀ x, u.count x = q x) → (u <+ w ↔ u <+ v)

/-- Fill any partial selection to the prescribed number of each letter. -/
theorem fill {u w : List α} (s : u <+ w) (q : α → Nat)
    (lo : ∀ x, u.count x ≤ q x) (hi : ∀ x, q x ≤ w.count x) :
    ∃ t, u <+ t ∧ t <+ w ∧ ∀ x, t.count x = q x := by
  induction s generalizing q with
  | slnil =>
    exact ⟨[],.slnil,.slnil,fun x => Nat.le_antisymm (lo x) (hi x)⟩
  | @cons u w x s ih =>
    by_cases h : q x ≤ w.count x
    · have hb (y : α) : q y ≤ w.count y := by
        by_cases he : x = y
        · subst y; exact h
        simpa [he] using hi y
      obtain ⟨t,hu,hw,ht⟩ := ih q lo hb
      exact ⟨t,hu,hw.cons x,ht⟩
    · let r := fun y => if x = y then q y - 1 else q y
      have hl (y : α) : u.count y ≤ r y := by
        unfold r
        split
        · subst y; have := s.count_le x; omega
        exact lo y
      have hh (y : α) : r y ≤ w.count y := by
        unfold r
        split
        · subst y; have z := hi x; rw [count_cons_self] at z; omega
        · next he => simpa [he] using hi y
      obtain ⟨t,hu,hw,ht⟩ := ih r hl hh
      refine ⟨x :: t,hu.cons x,hw.cons₂ x,?_⟩
      intro y
      by_cases he : x = y
      · subst y; rw [count_cons_self,ht]; simp only [r,if_true]; omega
      rw [count_cons_of_ne he,ht,show r y = q y by simp [r,he]]
  | @cons₂ u w x s ih =>
    let r := fun y => if x = y then q y - 1 else q y
    have hl (y : α) : u.count y ≤ r y := by
      unfold r
      split
      · subst y; have z := lo x; rw [count_cons_self] at z; omega
      · next he => simpa [he] using lo y
    have hh (y : α) : r y ≤ w.count y := by
      unfold r
      split
      · subst y; have z := hi x; rw [count_cons_self] at z; omega
      · next he => simpa [he] using hi y
    obtain ⟨t,hu,hw,ht⟩ := ih r hl hh
    refine ⟨x :: t,hu.cons₂ x,hw.cons₂ x,?_⟩
    intro y
    by_cases he : x = y
    · subst y
      have z := lo x
      rw [count_cons_self] at z
      rw [count_cons_self,ht]
      simp only [r,if_true]
      omega
    rw [count_cons_of_ne he,ht,show r y = q y by simp [r,he]]

def color (a b x : α) : Option Bool :=
  if x = a then some false else if x = b then some true else none

def project (a b : α) (w : List α) := w.filterMap (color a b)

theorem project_count (a b : α) (hab : a ≠ b) (w : List α) :
    (project a b w).count false = w.count a ∧ (project a b w).count true = w.count b := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons x w ih =>
    unfold project at *
    by_cases e : x = a
    · subst x; simp [color,ih.1,ih.2,hab]
    by_cases d : x = b
    · subst x; simp [color,ih.1,ih.2,e]
    simp [color,ih.1,ih.2,e,d]

/-- Lift a binary subword without selecting any third letter. -/
theorem lift_pair (a b : α) {w : List α} {u : Word} (s : u <+ project a b w) :
    ∃ t : List α, t <+ w ∧ project a b t = u ∧ ∀ y, y ≠ a → y ≠ b → t.count y = 0 := by
  obtain ⟨t,h,he⟩ := sublist_filterMap_iff.mp s
  let p := fun x => decide (x = a ∨ x = b)
  refine ⟨t.filter p,(filter_sublist).trans h,?_,?_⟩
  · rw [he]
    clear h he s
    induction t with
    | nil => rfl
    | cons x t ih =>
      unfold project at *
      simp [p] at ih
      by_cases ha : x = a
      · subst x; simp [p,color,ih]
      by_cases hb : x = b
      · subst x; simp [p,color,ih,ha]
      simp [p,color,ha,hb,ih]
  · intro y ha hb
    apply count_eq_zero_of_not_mem
    intro hm
    have hp := (mem_filter.mp hm).2
    simp [p,ha,hb] at hp

theorem send_pair {w v : List α} {q : α → Nat} (hi : ∀ x, q x ≤ w.count x)
    (e : sameData w v q) (a b : α) (hab : a ≠ b) (u : Word)
    (d : language (project a b w) (q a) (q b) u) :
    language (project a b v) (q a) (q b) u := by
  obtain ⟨ua,ub,s⟩ := d
  obtain ⟨t,ht,he,hzero⟩ := lift_pair a b s
  have hc := project_count a b hab t
  rw [he,ua,ub] at hc
  have lo (y : α) : t.count y ≤ q y := by
    by_cases ha : y = a
    · subst y; exact Nat.le_of_eq hc.1.symm
    by_cases hb : y = b
    · subst y; exact Nat.le_of_eq hc.2.symm
    rw [hzero y ha hb]; exact Nat.zero_le _
  obtain ⟨z,h1,h2,h3⟩ := fill ht q lo hi
  have hz := h1.trans ((e z h3).mp h2)
  exact ⟨ua,ub,he ▸ (hz.filterMap (color a b) : project a b t <+ project a b v)⟩

theorem pairs_determine (w v : List α) (hc : ∀ x, w.count x = v.count x)
    (he : ∀ a b, a ≠ b → project a b w = project a b v) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons y v => have := hc y; simp at this
  | cons x w ih =>
    cases v with
    | nil => have := hc x; simp at this
    | cons y v =>
      by_cases hxy : x = y
      · subst y
        apply congrArg (List.cons x)
        apply ih v
        · intro z; by_cases hx : x = z
          · subst z; simpa using hc x
          simpa [hx] using hc z
        · intro a b hab
          have hh := he a b hab
          unfold project at *
          cases h : color a b x <;> simpa [h] using hh
      have := he x y hxy
      simp [project,color,Ne.symm hxy] at this

/-- Pairwise quota sufficiency, on any alphabet with decidable equality. -/
theorem many_letters (w v : List α) (q : α → Nat)
    (hc : ∀ x, w.count x = v.count x) (hi : ∀ x, q x ≤ w.count x)
    (ok : ∀ a b, a ≠ b → Enough (w.count a) (w.count b) (q a) (q b))
    (e : sameData w v q) : w = v := by
  apply pairs_determine w v hc
  intro a b hab
  have h1 := project_count a b hab w
  have h2 := project_count a b hab v
  have hj (x : α) : q x ≤ v.count x := by rw [← hc]; exact hi x
  have e' : sameData v w q := fun z hz => (e z hz).symm
  exact sufficient (hi a) (hi b) (ok a b hab) _ _ h1.1 h1.2
    (h2.1.trans (hc a).symm) (h2.2.trans (hc b).symm)
    (fun u => ⟨send_pair hi e a b hab u,send_pair hj e' a b hab u⟩)

end Weave

/-! ## Inspection -/

#print Weave.language
#print Weave.Enough
#print Weave.Valid
#print Weave.sameData
#check Weave.day24
#check Weave.recover
#check Weave.exact_threshold
#check Weave.many_letters
#print axioms Weave.read_deck
#print axioms Weave.Stair.dualize
#print axioms Weave.Sim.dualize
#print axioms Weave.Stair.reverse
#print axioms Weave.Pick.reverse
#print axioms Weave.Sim.reverse
#print axioms Weave.pick_jump
#print axioms Weave.pick_shift
#print axioms Weave.corner
#print axioms Weave.switch
#print axioms Weave.Window.flip
#print axioms Weave.Window.bounds
#print axioms Weave.columns
#print axioms Weave.ceiling
#print axioms Weave.advance
#print axioms Weave.push
#print axioms Weave.impossible
#print axioms Weave.localize
#print axioms Weave.least
#print axioms Weave.no_low
#print axioms Weave.agree
#print axioms Weave.reconstruct
#print axioms Weave.conjecture24
#print axioms Weave.ordered
#print axioms Weave.unique_word
#print axioms Weave.Pick.omit
#print axioms Weave.Pick.insert
#print axioms Weave.Pick.remove
#print axioms Weave.Pick.tail
#print axioms Weave.Pick.fits
#print axioms Weave.Pick.later
#print axioms Weave.sub_to_minor
#print axioms Weave.minor_to_sub
#print axioms Weave.translate
#print axioms Weave.recover
#print axioms Weave.day24
#print axioms Weave.half_full
#print axioms Weave.sufficient
#print axioms Weave.send
#print axioms Weave.split_counts
#print axioms Weave.front
#print axioms Weave.split_grid
#print axioms Weave.slide
#print axioms Weave.obstruction
#print axioms Weave.invert_invert
#print axioms Weave.invert_count
#print axioms Weave.invert_lang
#print axioms Weave.Valid.swap
#print axioms Weave.exact_threshold
#print axioms Weave.fill
#print axioms Weave.project_count
#print axioms Weave.lift_pair
#print axioms Weave.send_pair
#print axioms Weave.pairs_determine
#print axioms Weave.many_letters
