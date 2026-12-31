module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_genus

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The image of a re-marked piece consists of its labelled open and the section. -/
theorem bigJFixed_cut_range {X C S Z : Scheme.{0}} (i : X ⟶ C) (s : S ⟶ X)
    (U : C.Opens) (e : U.toScheme ⟶ X) (he : e ≫ i = U.ι)
    (hc : Set.range e = (Set.range s)ᶜ) (b : Z ≅ X) :
    Set.range (b.hom ≫ i) = (U : Set C) ∪ Set.range (s ≫ i) := by
  have sub (x : X) : i x ∈ Set.range (b.hom ≫ i) := by
    obtain ⟨z,rfl⟩ := b.hom.surjective x
    exact ⟨z,rfl⟩
  rw [← U.range_ι,← he]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    by_cases hm : b.hom t ∈ Set.range s
    · obtain ⟨y,hy⟩ := hm
      exact .inr ⟨y,congrArg i hy⟩
    · have m : b.hom t ∈ Set.range e := by rw [hc]; exact hm
      obtain ⟨y,hy⟩ := m
      exact .inl ⟨y,congrArg i hy⟩
  · rintro (⟨y,rfl⟩|⟨y,rfl⟩)
    · exact sub (e y)
    · exact sub (s y)

/-- The marks of each cut side correspond exactly to original marks on it
and intersections with the other side. -/
theorem bigJFixed_cut_marks {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ}
    (G : PrestableMap q n) (σ : S ⟶ G.curve.total) (U : Fin 2 → G.curve.total.Opens)
    (hd : Pairwise fun i j => Disjoint (U i : Set G.curve.total) (U j))
    {m : Fin 2 → ℕ} (u : ∀ i, Fin (m i) ↪ Fin n)
    (full : ∀ a, ∃ i b, u i b = a)
    (hu : ∀ i b, Set.range (G.curve.marking (u i b)) ⊆ U i)
    (A : ∀ i, PrestableMap q (m i + 1)) (j : ∀ i, (A i).curve.total ⟶ G.curve.total)
    [∀ i, IsClosedImmersion (j i)]
    (ran : ∀ i, Set.range (j i) = (U i : Set G.curve.total) ∪ Set.range σ)
    (last : ∀ i, (A i).curve.marking (Fin.last (m i)) ≫ j i = σ)
    (old : ∀ i (b : Fin (m i)), (A i).curve.marking b.castSucc ≫ j i = G.curve.marking (u i b))
    (i : Fin 2) (x : (A i).curve.total) :
    (∃ a, x ∈ Set.range ((A i).curve.marking a)) ↔
      (∃ a, j i x ∈ Set.range (G.curve.marking a)) ∨ ∃ l, i ≠ l ∧ j i x ∈ Set.range (j l) := by
  have inj := (IsClosedImmersion.isClosedEmbedding (j i)).injective
  have node (hx : j i x ∈ Set.range σ) : ∃ a, x ∈ Set.range ((A i).curve.marking a) := by
    rw [← last i] at hx
    obtain ⟨z,hz⟩ := hx
    exact ⟨_,z,inj hz⟩
  have side : j i x ∈ (U i : Set G.curve.total) ∪ Set.range σ := by
    rw [← ran]; exact Set.mem_range_self _
  constructor
  · rintro ⟨a,y,rfl⟩
    cases a using Fin.lastCases with
    | last =>
      refine .inr ⟨1-i,by fin_cases i <;> decide,?_⟩
      rw [ran,← Scheme.Hom.comp_apply,last]
      exact .inr (Set.mem_range_self y)
    | cast b => exact .inl ⟨u i b,y,by rw [← old]; rfl⟩
  · rintro (⟨a,ha⟩|⟨l,hl,hx⟩)
    · obtain ⟨l,b,rfl⟩ := full a
      by_cases h : i = l
      · subst l
        rw [← old] at ha
        obtain ⟨y,hy⟩ := ha
        exact ⟨_,y,inj hy⟩
      exact node (side.resolve_left fun e => Set.disjoint_left.mp (hd h) e (hu l b ha))
    rw [ran] at hx
    rcases hx with hx|hx
    · exact node (side.resolve_left fun a => Set.disjoint_left.mp (hd hl) a hx)
    · exact node hx

/-- Put back the separating marks on a given bicartesian cut and compare stability. -/
theorem bigJFixed_remark_pushout {S V : Scheme.{0}} {q : V ⟶ S} [LocallyOfFiniteType q]
    {n : ℕ} (G : PrestableMap q n) (hg : Stack.GenusZero G.curve.toBase)
    (σ : S ⟶ G.curve.total) (hs : σ ≫ G.curve.toBase = 𝟙 S)
    (U : Fin 2 → G.curve.total.Opens)
    (hd : Pairwise fun i j => Disjoint (U i : Set G.curve.total) (U j))
    (hc : (U 0 : Set G.curve.total) ∪ U 1 = (Set.range σ)ᶜ)
    {X : Fin 2 → Scheme.{0}} (l : ∀ w, X w ⟶ G.curve.total) [∀ w, IsClosedImmersion (l w)]
    (s : ∀ w, S ⟶ X w) (es : ∀ w, s w ≫ l w = σ)
    (pb : IsPullback (s 0) (s 1) (l 0) (l 1)) (po : IsPushout (s 0) (s 1) (l 0) (l 1))
    (pieces : ∀ w, ∃ _ : PrestableFamily (l w ≫ G.curve.toBase),
      Set.range (s w) ⊆ (l w ≫ G.curve.toBase).smoothLocus ∧
      ∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ l w = (U w).ι ∧
        Set.range e = (Set.range (s w))ᶜ)
    {m : Fin 2 → ℕ} (u : ∀ i, Fin (m i) ↪ Fin n)
    (full : ∀ a, ∃ i b, u i b = a)
    (hu : ∀ i b, Set.range (G.curve.marking (u i b)) ⊆ U i) :
    ∃ (A : ∀ i, PrestableMap q (m i + 1)) (j : ∀ i, (A i).curve.total ⟶ G.curve.total),
      (∀ i, Stack.GenusZero (A i).curve.toBase) ∧ (G.IsStableMap ↔ ∀ i, (A i).IsStableMap) ∧
      (∀ i, IsClosedImmersion (j i)) ∧ (∀ i, j i ≫ G.map = (A i).map) ∧
      (∀ i, Set.range (j i) = (U i : Set G.curve.total) ∪ Set.range σ) ∧
      (∀ i, (A i).curve.marking (Fin.last (m i)) ≫ j i = σ) ∧
      (∀ i (b : Fin (m i)), (A i).curve.marking b.castSucc ≫ j i = G.curve.marking (u i b)) ∧
      (∀ i, (A i).ev (Fin.last (m i)) = σ ≫ G.map) ∧
      (∀ i (b : Fin (m i)), (A i).ev b.castSucc = G.ev (u i b)) ∧
      IsPullback ((A 0).curve.marking (Fin.last _)) ((A 1).curve.marking (Fin.last _)) (j 0) (j 1) ∧
      IsPushout ((A 0).curve.marking (Fin.last _)) ((A 1).curve.marking (Fin.last _)) (j 0) (j 1) := by
  have cut (w : Fin 2) : ∃ (A : PrestableMap q (m w+1)) (b : A.curve.total ≅ X w),
      b.hom ≫ l w ≫ G.map = A.map ∧ b.hom ≫ l w ≫ G.curve.toBase = A.curve.toBase ∧
      A.curve.marking (Fin.last _) ≫ b.hom = s w ∧
      (∀ a : Fin (m w), A.curve.marking a.castSucc ≫ b.hom ≫ l w = G.curve.marking (u w a)) ∧
      A.ev (Fin.last _) = s w ≫ l w ≫ G.map ∧ (∀ a : Fin (m w), A.ev a.castSucc = G.ev (u w a)) := by
    obtain ⟨hp,sm,e,op,fac,co⟩ := pieces w
    exact bigJFixed_cut_markings G (l w) (s w) (by rw [← Category.assoc,es,hs])
      sm _ e fac co (u w) (hu w)
  choose A b map base endpt old evlast ev using cut
  let j (w) := (b w).hom ≫ l w
  have closed (w) : IsClosedImmersion (j w) := by unfold j; infer_instance
  have mp (w) : j w ≫ G.map = (A w).map := (Category.assoc ..).trans (map w)
  have gen (w) : Stack.GenusZero (A w).curve.toBase := by
    rw [← base w,← Category.assoc]
    exact bigJFixed_cut_genus _ hg (j w)
  have ran (w) : Set.range (j w) = (U w : Set G.curve.total) ∪ Set.range σ := by
    obtain ⟨_,_,e,_,fac,co⟩ := pieces w
    exact (bigJFixed_cut_range _ _ _ e fac co (b w)).trans (by rw [es])
  have last (w) : (A w).curve.marking (Fin.last _) ≫ j w = σ := by
    unfold j; rw [← Category.assoc,endpt]; exact es w
  have cov (z : G.curve.total) : ∃ w, z ∈ Set.range (j w) := by
    by_cases hz : z ∈ Set.range σ
    · exact ⟨0,by rw [ran]; exact .inr hz⟩
    have mem : z ∈ (U 0 : Set G.curve.total) ∪ U 1 := by rw [hc]; exact hz
    obtain ⟨w,hw⟩ : ∃ w, z ∈ U w := mem.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩)
    exact ⟨w,by rw [ran]; exact .inl hw⟩
  refine ⟨A,j,gen,bigJFixed_clutch_stability A G gen hg j mp cov
    (bigJFixed_cut_marks G σ U hd u full hu A j ran last old),closed,mp,ran,last,old,?_,ev,?_,?_⟩
  · intro w; rw [evlast,← Category.assoc,es]
  · exact pb.of_iso (Iso.refl _) (b 0).symm (b 1).symm (Iso.refl _)
      (by simp [← endpt]) (by simp [← endpt]) (by simp [j]) (by simp [j])
  · exact po.of_iso (Iso.refl _) (b 0).symm (b 1).symm (Iso.refl _)
      (by simp [← endpt]) (by simp [← endpt]) (by simp [j]) (by simp [j])

/-- Re-mark both branches of a stable-map cut at the attaching point.
All retained evaluations agree, both last evaluations are the node value,
and stability is equivalent before and after cutting. -/
theorem bigJFixed_branch_remark {S V : Scheme.{0}} {q : V ⟶ S} [LocallyOfFiniteType q]
    {n : ℕ} (G : PrestableMap q n) (hg : Stack.GenusZero G.curve.toBase)
    (σ : S ⟶ G.curve.total) (hs : σ ≫ G.curve.toBase = 𝟙 S)
    (h : ∀ y : S, bigJFixedSectionChart G.curve.toBase σ y)
    (U : Fin 2 → G.curve.total.Opens) [∀ w, QuasiCompact (U w).ι]
    (hd : Pairwise fun i j => Disjoint (U i : Set G.curve.total) (U j))
    (hc : (U 0 : Set G.curve.total) ∪ U 1 = (Set.range σ)ᶜ)
    (rep : ∀ w (y : S), ∃ x, G.curve.toBase x = y ∧ x ∈ U w)
    {m : Fin 2 → ℕ} (u : ∀ i, Fin (m i) ↪ Fin n)
    (full : ∀ a, ∃ i b, u i b = a)
    (hu : ∀ i b, Set.range (G.curve.marking (u i b)) ⊆ U i) :
    ∃ (A : ∀ i, PrestableMap q (m i + 1)) (j : ∀ i, (A i).curve.total ⟶ G.curve.total),
      (∀ i, Stack.GenusZero (A i).curve.toBase) ∧ (G.IsStableMap ↔ ∀ i, (A i).IsStableMap) ∧
      (∀ i, IsClosedImmersion (j i)) ∧ (∀ i, j i ≫ G.map = (A i).map) ∧
      (∀ i, Set.range (j i) = (U i : Set G.curve.total) ∪ Set.range σ) ∧
      (∀ i, (A i).curve.marking (Fin.last (m i)) ≫ j i = σ) ∧
      (∀ i (b : Fin (m i)), (A i).curve.marking b.castSucc ≫ j i = G.curve.marking (u i b)) ∧
      (∀ i, (A i).ev (Fin.last (m i)) = σ ≫ G.map) ∧
      (∀ i (b : Fin (m i)), (A i).ev b.castSucc = G.ev (u i b)) ∧
      IsPullback ((A 0).curve.marking (Fin.last _)) ((A 1).curve.marking (Fin.last _)) (j 0) (j 1) ∧
      IsPushout ((A 0).curve.marking (Fin.last _)) ((A 1).curve.marking (Fin.last _)) (j 0) (j 1) := by
  have d := hd (show (0 : Fin 2) ≠ 1 by decide)
  obtain ⟨s,es,pb,po,pieces⟩ := bigJFixed_cut_family _ hg σ hs U d hc
    (bigJFixed_cut_label _ σ hs U d hc rep h)
  refine bigJFixed_remark_pushout G hg σ hs U hd hc (fun w => (U w).ι.ker.subschemeι)
    s es pb po ?_ u full hu
  intro w
  obtain ⟨hp,_,sm,op,_⟩ := pieces w
  exact ⟨hp,sm,op⟩

end HodgeAtoms
