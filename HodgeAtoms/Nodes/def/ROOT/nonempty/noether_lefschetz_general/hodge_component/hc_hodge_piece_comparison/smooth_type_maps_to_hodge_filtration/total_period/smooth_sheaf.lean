module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.smooth_presheaf
public import HodgeConjecture.Mathlib.Algebra.Homology.KernelAcyclic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ShrinkingLemma
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Subcomplex
import TauCeti.Geometry.Manifold.SmoothSingular.Subdivision
import TauCeti.Algebra.Homology.LinearYoneda
import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
import Oka.Algebra.Category.ModuleCat.Sheaf.Stalk
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import StacksCore.Algebra.Homology.ShortComplex.HomologicalComplex
import StacksFrontier.Topology.Sheaves.Cohomology.CechVanishingCriteria.OnABasisDegreeOne
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantSheafCompletionQuotient
import Mathlib.CategoryTheory.Functor.Category
import TauCeti.Geometry.Manifold.SmoothSingular.Contractible
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Contractible
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.Cochain
import HodgeConjecture.Mathlib.Topology.Sheaves.StalkExact
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Category.Grp.FilteredColimits

public section

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff Simplicial

namespace HodgeAtoms

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y]

/-- Flasqueness is invariant under isomorphism of additive presheaves. -/
lemma presheaf_isFlasque_of_iso
    {X : TopCat} {P Q : TopCat.Presheaf AddCommGrpCat X} (e : P ≅ Q) [P.IsFlasque] :
    Q.IsFlasque where
  epi {U V} i := by
    have hcomp : Epi (e.hom.app U ≫ Q.map i) := by
      rw [← e.hom.naturality i]
      infer_instance
    exact CategoryTheory.epi_of_epi (e.hom.app U) (Q.map i)

lemma coveringSieveOpenFamilyOn_isOpen (X : TopCat) {U : Opens X}
    (S : (Opens.grothendieckTopology X).Cover U) (I : S.Arrow) :
    IsOpen (AlgebraicTopology.Singular.coveringSieveOpenFamilyOn X S I) :=
  I.Y.isOpen.preimage continuous_subtype_val

/-- The domains of a covering sieve cover the covered open set. -/
lemma coveringSieveOpenFamilyOn_iUnion (X : TopCat) {U : Opens X}
    (S : (Opens.grothendieckTopology X).Cover U) :
    ⋃ I, AlgebraicTopology.Singular.coveringSieveOpenFamilyOn X S I = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨V, f, hf, hx⟩ :=
    ((Opens.mem_grothendieckTopology X).mp S.2) x.1 x.2
  exact Set.mem_iUnion.mpr
    ⟨GrothendieckTopology.Cover.Arrow.mk V f hf, hx⟩

/-- On a paracompact Hausdorff open set, a covering sieve admits an open refinement whose
closures are locally finite and remain subordinate to the original sieve members. -/
theorem exists_coveringSieve_locallyFinite_closedRefinement
    (X : TopCat) {U : Opens X} [ParacompactSpace U] [T2Space U]
    (S : (Opens.grothendieckTopology X).Cover U) :
    ∃ W : S.Arrow → Set U,
      (∀ I, IsOpen (W I)) ∧ ⋃ I, W I = Set.univ ∧
        LocallyFinite (fun I ↦ closure (W I)) ∧
          ∀ I, closure (W I) ⊆ AlgebraicTopology.Singular.coveringSieveOpenFamilyOn X S I := by
  obtain ⟨V, hVopen, hVcover, hVfinite, hVsub⟩ := precise_refinement
    (AlgebraicTopology.Singular.coveringSieveOpenFamilyOn X S)
    (coveringSieveOpenFamilyOn_isOpen X S)
    (coveringSieveOpenFamilyOn_iUnion X S)
  obtain ⟨W, hWcover, hWopen, hWsub⟩ :=
    exists_iUnion_eq_closure_subset hVopen hVfinite.point_finite hVcover
  refine ⟨W, hWopen, hWcover, ?_, fun I ↦ (hWsub I).trans (hVsub I)⟩
  exact (hVfinite.subset fun I ↦ subset_closure.trans (hWsub I)).closure

/-- The ambient open subset in `Y` determined by an open subset of an open subset. -/
def ambientOpen (U : Opens Y) (V : Opens U) : Opens Y :=
  ⟨Subtype.val '' (V : Set U),
    U.isOpen.isOpenMap_subtype_val (V : Set U) V.isOpen⟩

@[simp]
lemma mem_ambientOpen_iff (U : Opens Y) (V : Opens U) (x : U) :
    (x.1 : Y) ∈ ambientOpen U V ↔ x ∈ V := by
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have h : y = x := Subtype.ext hxy
  exact show x ∈ (V : Set U) from h ▸ hy

lemma ambientOpen_le (U : Opens Y) (V : Opens U) : ambientOpen U V ≤ U := by
  rintro x ⟨y, -, rfl⟩
  exact y.2

/-- Raw representatives of a matching family of first-plus smooth cochains agree on some
neighborhood of every point of a pairwise overlap. -/
lemma exists_smoothOpen_eq_of_plus_matchingFamily
    {U : Opens Y} (S : (Opens.grothendieckTopology (TopCat.of Y)).Cover U) (n : ℕ)
    (s : Meq ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
      (smoothCochainPresheaf (d := d) (Y := Y) n)) S)
    (φ : ∀ I : S.Arrow, smoothOpenCochains (d := d) (.op I.Y) n)
    (hφ : ∀ I : S.Arrow,
      ((Opens.grothendieckTopology (TopCat.of Y)).toPlus
        (smoothCochainPresheaf (d := d) (Y := Y) n)).app (.op I.Y) (φ I) = s I)
    (I J : S.Arrow) (x : Y) (hxI : x ∈ I.Y) (hxJ : x ∈ J.Y) :
    ∃ (V : Opens Y) (a : V ⟶ I.Y) (b : V ⟶ J.Y), x ∈ V ∧
      (smoothCochainPresheaf (d := d) (Y := Y) n).map a.op (φ I) =
        (smoothCochainPresheaf (d := d) (Y := Y) n).map b.op (φ J) := by
  let eI : I.Y ⊓ J.Y ⟶ I.Y := homOfLE inf_le_left
  let eJ : I.Y ⊓ J.Y ⟶ J.Y := homOfLE inf_le_right
  let rel : S.Relation := GrothendieckTopology.Cover.Relation.mk'
    { Z := I.Y ⊓ J.Y
      g₁ := eI
      g₂ := eJ }
  have hplus := s.condition rel
  let η := (Opens.grothendieckTopology (TopCat.of Y)).toPlus
    (smoothCochainPresheaf (d := d) (Y := Y) n)
  have hplus' :
      η.app (.op (I.Y ⊓ J.Y))
          ((smoothCochainPresheaf (d := d) (Y := Y) n).map eI.op (φ I)) =
        η.app (.op (I.Y ⊓ J.Y))
          ((smoothCochainPresheaf (d := d) (Y := Y) n).map eJ.op (φ J)) := by
    calc
      _ = ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
          (smoothCochainPresheaf (d := d) (Y := Y) n)).map eI.op
            (η.app (.op I.Y) (φ I)) := by
              simpa only [ConcreteCategory.comp_apply] using
                ConcreteCategory.congr_hom (η.naturality eI.op) (φ I)
      _ = ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
          (smoothCochainPresheaf (d := d) (Y := Y) n)).map eI.op (s I) := by rw [hφ I]
      _ = ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
          (smoothCochainPresheaf (d := d) (Y := Y) n)).map eJ.op (s J) := hplus
      _ = ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
          (smoothCochainPresheaf (d := d) (Y := Y) n)).map eJ.op
            (η.app (.op J.Y) (φ J)) := by rw [hφ J]
      _ = η.app (.op (I.Y ⊓ J.Y))
          ((smoothCochainPresheaf (d := d) (Y := Y) n).map eJ.op (φ J)) := by
              simpa only [ConcreteCategory.comp_apply] using
                (ConcreteCategory.congr_hom (η.naturality eJ.op) (φ J)).symm
  let δ : smoothOpenCochains (d := d) (.op (I.Y ⊓ J.Y)) n :=
    (smoothCochainPresheaf (d := d) (Y := Y) n).map eI.op (φ I) -
      (smoothCochainPresheaf (d := d) (Y := Y) n).map eJ.op (φ J)
  have hδplus :
      ((Opens.grothendieckTopology (TopCat.of Y)).toPlus
        (smoothCochainPresheaf (d := d) (Y := Y) n)).app (.op (I.Y ⊓ J.Y)) δ = 0 := by
    rw [map_sub, hplus', sub_self]
  obtain ⟨T, hT⟩ :=
    (smoothSingularCochain_toPlus_eq_zero_iff (d := d) (I.Y ⊓ J.Y) n δ).mp hδplus
  obtain ⟨V, f, hf, hxV⟩ :=
    ((Opens.mem_grothendieckTopology (TopCat.of Y)).mp T.2) x ⟨hxI, hxJ⟩
  let A : T.Arrow := GrothendieckTopology.Cover.Arrow.mk V f hf
  refine ⟨V, f ≫ eI, f ≫ eJ, hxV, ?_⟩
  have hz := hT A
  rw [map_sub, sub_eq_zero] at hz
  rw [op_comp, (smoothCochainPresheaf (d := d) (Y := Y) n).map_comp eI.op f.op,
    ConcreteCategory.comp_apply,
    op_comp, (smoothCochainPresheaf (d := d) (Y := Y) n).map_comp eJ.op f.op,
    ConcreteCategory.comp_apply]
  exact hz

/-- On a paracompact Hausdorff open set, every section of the second plus construction of the
smooth cochain presheaf lifts to the first plus construction. -/
theorem smoothCochain_plusToPlus_surjective_on
    (U : Opens Y) [ParacompactSpace U] [T2Space U] (n : ℕ) :
    Function.Surjective
      (((Opens.grothendieckTopology (TopCat.of Y)).toPlus
        ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
          (smoothCochainPresheaf (d := d) (Y := Y) n))).app (.op U)) := by
  classical
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := smoothCochainPresheaf (d := d) (Y := Y) n
  intro y
  obtain ⟨S, s, rfl⟩ := GrothendieckTopology.Plus.exists_rep y
  choose φ hφ using fun I : S.Arrow ↦
    smoothSingularCochain_toPlus_exists_rep (d := d) I.Y n (s I)
  obtain ⟨W, hWopen, hWcover, hWfinite, hWsub⟩ :=
    exists_coveringSieve_locallyFinite_closedRefinement (TopCat.of Y) S
  have hWmem (x : U) : ∃ I : S.Arrow, x ∈ W I := by
    have hx : x ∈ ⋃ I, W I := by rw [hWcover]; trivial
    simpa only [Set.mem_iUnion] using hx
  choose b hb using hWmem
  have hbY (x : U) : (x.1 : Y) ∈ (b x).Y :=
    hWsub (b x) (subset_closure (hb x))
  have hlocalEq (x : U) (I : S.Arrow) (hxI : x ∈ closure (W I)) :
      ∃ (V : Opens Y) (a : V ⟶ (b x).Y) (c : V ⟶ I.Y),
        (x.1 : Y) ∈ V ∧
          P.map a.op (φ (b x)) = P.map c.op (φ I) :=
    exists_smoothOpen_eq_of_plus_matchingFamily S n s φ hφ
      (b x) I x.1 (hbY x) (hWsub I hxI)
  let E (x : U) (I : S.Arrow) : Opens Y :=
    if h : x ∈ closure (W I) then (hlocalEq x I h).choose else ⊤
  have hE (x : U) (I : S.Arrow) (hxI : x ∈ closure (W I)) :
      ∃ (a : E x I ⟶ (b x).Y) (c : E x I ⟶ I.Y),
        (x.1 : Y) ∈ E x I ∧
          P.map a.op (φ (b x)) = P.map c.op (φ I) := by
    rw [show E x I = (hlocalEq x I hxI).choose by simp [E, hxI]]
    exact (hlocalEq x I hxI).choose_spec
  let Nset (x : U) : Set U :=
    W (b x) ∩
      (⋂ I ∈ {I | x ∈ closure (W I)},
        Subtype.val ⁻¹' (E x I : Set Y)) ∩
      (⋂ (I : S.Arrow) (_ : x ∉ closure (W I)), (closure (W I))ᶜ)
  have hNset_mem (x : U) : Nset x ∈ nhds x := by
    have hWnhds : W (b x) ∈ nhds x := (hWopen (b x)).mem_nhds (hb x)
    have hfinite : {I | x ∈ closure (W I)}.Finite :=
      hWfinite.point_finite x
    have hEqnhds :
        (⋂ I ∈ {I | x ∈ closure (W I)},
          Subtype.val ⁻¹' (E x I : Set Y)) ∈ nhds x := by
      refine (Filter.biInter_mem hfinite).2 (fun I hIx ↦ ?_)
      exact ((E x I).isOpen.preimage continuous_subtype_val).mem_nhds
        ((hE x I hIx).choose_spec.choose_spec.1)
    have hAvoid :
        (⋂ (I : S.Arrow) (_ : x ∉ closure (W I)), (closure (W I))ᶜ) ∈ nhds x :=
      hWfinite.iInter_compl_mem_nhds (fun I ↦ isClosed_closure) x
    exact Filter.inter_mem (Filter.inter_mem hWnhds hEqnhds) hAvoid
  let Nsub (x : U) : Opens U :=
    ⟨interior (Nset x), isOpen_interior⟩
  have hxNsub (x : U) : x ∈ Nsub x :=
    mem_interior_iff_mem_nhds.mpr (hNset_mem x)
  let N (x : U) : Opens Y := ambientOpen U (Nsub x)
  have hxN (x : U) : (x.1 : Y) ∈ N x :=
    (mem_ambientOpen_iff U (Nsub x) x).2 (hxNsub x)
  have hN_le_U (x : U) : N x ≤ U := ambientOpen_le U (Nsub x)
  have hNsub_Nset (x : U) : (Nsub x : Set U) ⊆ Nset x :=
    interior_subset
  have hN_le_component (x : U) : N x ≤ (b x).Y := by
    intro z hz
    obtain ⟨zU, hzN, rfl⟩ := hz
    have hzW : zU ∈ W (b x) := (hNsub_Nset x hzN).1.1
    exact hWsub (b x) (subset_closure hzW)
  have hN_le_E (x : U) (I : S.Arrow) (hxI : x ∈ closure (W I)) :
      N x ≤ E x I := by
    intro z hz
    obtain ⟨zU, hzN, rfl⟩ := hz
    have hzEq := (hNsub_Nset x hzN).1.2
    exact Set.mem_iInter₂.mp hzEq I hxI
  have hN_meets_W (x : U) (I : S.Arrow)
      (hmeet : ((Nsub x : Set U) ∩ W I).Nonempty) :
      x ∈ closure (W I) := by
    by_contra hxI
    obtain ⟨z, hzN, hzW⟩ := hmeet
    have hzAvoid := (hNsub_Nset x hzN).2
    have hznot : z ∉ closure (W I) := Set.mem_iInter₂.mp hzAvoid I hxI
    exact hznot (subset_closure hzW)
  let iNU (x : U) : N x ⟶ U := homOfLE (hN_le_U x)
  let iNB (x : U) : N x ⟶ (b x).Y := homOfLE (hN_le_component x)
  let φN (x : U) : smoothOpenCochains (d := d) (.op (N x)) n :=
    P.map (iNB x).op (φ (b x))
  have hφN (x z : U) :
      P.map (homOfLE (inf_le_left : N x ⊓ N z ≤ N x)).op (φN x) =
        P.map (homOfLE (inf_le_right : N x ⊓ N z ≤ N z)).op (φN z) := by
    apply (smoothSingularCochainEquivSimplexFunction (d := d) (.op (N x ⊓ N z)) n).injective
    ext r
    let q : ↑(N x ⊓ N z) :=
      (TopCat.of ↑(N x ⊓ N z)).toSSetObjEquiv
        (Opposite.op (SimplexCategory.mk n)) r.1 (Classical.arbitrary _)
    have hmeet : ((Nsub x : Set U) ∩ W (b z)).Nonempty := by
      let qU : U := ⟨q.1, hN_le_U x q.2.1⟩
      refine ⟨qU, ?_, ?_⟩
      · exact (mem_ambientOpen_iff U (Nsub x) qU).1 q.2.1
      · exact (hNsub_Nset z
          ((mem_ambientOpen_iff U (Nsub z) qU).1 q.2.2)).1.1
    have hxz : x ∈ closure (W (b z)) := hN_meets_W x (b z) hmeet
    obtain ⟨a, c, -, heq⟩ := hE x (b z) hxz
    let l : N x ⊓ N z ⟶ N x := homOfLE inf_le_left
    let rgt : N x ⊓ N z ⟶ N z := homOfLE inf_le_right
    let k : N x ⊓ N z ⟶ E x (b z) :=
      homOfLE (inf_le_left.trans (hN_le_E x (b z) hxz))
    have hleft : l ≫ iNB x = k ≫ a := Subsingleton.elim _ _
    have hright : rgt ≫ iNB z = k ≫ c := Subsingleton.elim _ _
    have hleftOp : (iNB x).op ≫ l.op = a.op ≫ k.op := by
      simpa only [op_comp] using congrArg Quiver.Hom.op hleft
    have hrightOp : (iNB z).op ≫ rgt.op = c.op ≫ k.op := by
      simpa only [op_comp] using congrArg Quiver.Hom.op hright
    have hres : P.map l.op (φN x) = P.map rgt.op (φN z) := by
      dsimp only [φN]
      calc
        P.map l.op (P.map (iNB x).op (φ (b x))) =
            P.map ((iNB x).op ≫ l.op) (φ (b x)) := by
              rw [P.map_comp (iNB x).op l.op, ConcreteCategory.comp_apply]
        _ = P.map (a.op ≫ k.op) (φ (b x)) := by rw [hleftOp]
        _ = P.map k.op (P.map a.op (φ (b x))) := by
              rw [P.map_comp a.op k.op, ConcreteCategory.comp_apply]
        _ = P.map k.op (P.map c.op (φ (b z))) := congrArg _ heq
        _ = P.map (c.op ≫ k.op) (φ (b z)) := by
              rw [P.map_comp c.op k.op, ConcreteCategory.comp_apply]
        _ = P.map ((iNB z).op ≫ rgt.op) (φ (b z)) := by rw [hrightOp]
        _ = P.map rgt.op (P.map (iNB z).op (φ (b z))) := by
              rw [P.map_comp (iNB z).op rgt.op, ConcreteCategory.comp_apply]
    simp only [smoothSingularCochainEquivSimplexFunction_apply]
    exact congrArg
      (fun θ ↦ smoothSingularCochainToSimplexFunction (d := d) (.op (N x ⊓ N z)) n θ r)
      hres
  obtain ⟨ψ, hψ⟩ := exists_smoothOpenCochain_of_compatibleOnSimplexBasis
    (U := .op U) (fun x : U ↦ .op (N x)) (fun x ↦ (iNU x).op) n φN (by
      intro x z sx sz hs
      obtain ⟨r, hrs, hrz⟩ := exists_smoothOpenSimplex_inf_of_eq (iNU x) (iNU z) n sx sz hs
      have heval := congrArg
        (fun θ ↦ smoothSingularCochainToSimplexFunction (d := d) (.op (N x ⊓ N z)) n θ r)
        (hφN x z)
      have hl := congrFun (smoothSingularCochainToSimplexFunction_naturality
        (homOfLE inf_le_left).op n (φN x)) r
      have hr := congrFun (smoothSingularCochainToSimplexFunction_naturality
        (homOfLE inf_le_right).op n (φN z)) r
      calc
        smoothSingularCochainToSimplexFunction (d := d) (.op (N x)) n (φN x) sx =
            smoothSingularCochainToSimplexFunction (d := d) (.op (N x)) n (φN x)
              (smoothOpenSimplexMap (homOfLE inf_le_left).op n r) :=
          congrArg _ hrs.symm
        _ = smoothSingularCochainToSimplexFunction (d := d) (.op (N x ⊓ N z)) n
              (P.map (homOfLE inf_le_left).op (φN x)) r := hl.symm
        _ = smoothSingularCochainToSimplexFunction (d := d) (.op (N x ⊓ N z)) n
              (P.map (homOfLE inf_le_right).op (φN z)) r := heval
        _ = smoothSingularCochainToSimplexFunction (d := d) (.op (N z)) n (φN z)
              (smoothOpenSimplexMap (homOfLE inf_le_right).op n r) := hr
        _ = smoothSingularCochainToSimplexFunction (d := d) (.op (N z)) n (φN z) sz :=
          congrArg _ hrz)
  let t : ToType ((J.plusObj P).obj (.op U)) := (J.toPlus P).app (.op U) ψ
  have htN (x : U) :
      (J.plusObj P).map (iNU x).op t =
        (J.plusObj P).map (iNB x).op (s (b x)) := by
    let η := J.toPlus P
    calc
      (J.plusObj P).map (iNU x).op t =
          η.app (.op (N x)) (P.map (iNU x).op ψ) :=
            (ConcreteCategory.congr_hom (η.naturality (iNU x).op) ψ).symm
      _ = η.app (.op (N x)) (φN x) := congrArg _ (hψ x)
      _ = η.app (.op (N x)) (P.map (iNB x).op (φ (b x))) := rfl
      _ = (J.plusObj P).map (iNB x).op
          (η.app (.op (b x).Y) (φ (b x))) :=
            ConcreteCategory.congr_hom (η.naturality (iNB x).op) (φ (b x))
      _ = (J.plusObj P).map (iNB x).op (s (b x)) :=
        congrArg _ (hφ (b x))
  refine ⟨t, ?_⟩
  rw [GrothendieckTopology.Plus.toPlus_mk S t]
  congr 1
  apply Meq.ext
  intro I
  apply GrothendieckTopology.Plus.sep P
    ⟨AlgebraicTopology.Singular.openFamilySieve
        (fun x : I.Y ↦ N ⟨x.1, I.f.le x.2⟩ ⊓ I.Y),
      Stacks.Cohomology.Basis.coverSieve_mem (fun _ ↦ inf_le_right) (by
        intro z hz
        let x : I.Y := ⟨z, hz⟩
        exact Opens.mem_iSup.mpr ⟨x, ⟨hxN ⟨x.1, I.f.le x.2⟩, x.2⟩⟩)⟩
  intro A
  obtain ⟨x, hAx⟩ := A.hf
  let xU : U := ⟨x.1, I.f.le x.2⟩
  let aN : A.Y ⟶ N xU := homOfLE (hAx.trans inf_le_left)
  let aI : A.Y ⟶ I.Y := A.f
  let aU : A.Y ⟶ U := A.f ≫ I.f
  let aB : A.Y ⟶ (b xU).Y := aN ≫ iNB xU
  have hleft : aI ≫ I.f = aN ≫ iNU xU := Subsingleton.elim _ _
  have hrestrict := congrArg
    (fun q ↦ (J.plusObj P).map aN.op q) (htN xU)
  have hrestrict' :
      (J.plusObj P).map aU.op t =
        (J.plusObj P).map aB.op (s (b xU)) := by
    have haU : aU = aN ≫ iNU xU := hleft
    have haB : aB = aN ≫ iNB xU := rfl
    rw [haU, haB, op_comp, op_comp, (J.plusObj P).map_comp,
      (J.plusObj P).map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    exact hrestrict
  let rel : S.Relation := GrothendieckTopology.Cover.Relation.mk'
    { Z := A.Y
      g₁ := aB
      g₂ := aI }
  have hsrel := s.condition rel
  change (J.plusObj P).map aB.op (s (b xU)) =
    (J.plusObj P).map aI.op (s I) at hsrel
  change (J.plusObj P).map A.f.op
      ((J.plusObj P).map I.f.op t) =
    (J.plusObj P).map A.f.op (s I)
  rw [← ConcreteCategory.comp_apply, ← (J.plusObj P).map_comp,
    ← op_comp]
  exact hrestrict'.trans hsrel

/-- Flasqueness descends along a pointwise epimorphism of additive presheaves. -/
lemma presheaf_isFlasque_of_epi
    {X : TopCat} {P Q : TopCat.Presheaf AddCommGrpCat X} (f : P ⟶ Q)
    [P.IsFlasque] [∀ U, Epi (f.app U)] : Q.IsFlasque where
  epi {U V} i := by
    have hcomp : Epi (f.app U ≫ Q.map i) := by
      rw [← f.naturality i]
      infer_instance
    exact CategoryTheory.epi_of_epi (f.app U) (Q.map i)

/-- On a hereditarily paracompact Hausdorff space, the degreewise double-plus smooth-cochain
presheaves are flasque. -/
instance smoothCochainPlusPlus_isFlasque [T2Space Y]
    [∀ V : Opens Y, ParacompactSpace V] (n : ℕ) :
    TopCat.Presheaf.IsFlasque
      ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
        ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
          (smoothCochainPresheaf (d := d) (Y := Y) n))) := by
  have hEpi : ∀ V : (Opens (TopCat.of Y))ᵒᵖ, Epi
      (((Opens.grothendieckTopology (TopCat.of Y)).toPlus
        ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
          (smoothCochainPresheaf (d := d) (Y := Y) n))).app V) := by
    intro V
    rw [AddCommGrpCat.epi_iff_surjective]
    exact smoothCochain_plusToPlus_surjective_on V.unop n
  exact @presheaf_isFlasque_of_epi (TopCat.of Y) _ _
    ((Opens.grothendieckTopology (TopCat.of Y)).toPlus
      ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
        (smoothCochainPresheaf (d := d) (Y := Y) n))) inferInstance hEpi

/-- The nonnegative complex of sheaves of smooth singular cochains, obtained by sheafifying
the smooth cochain presheaf complex. Abbreviation so term computations are directly
applicable. -/
noncomputable abbrev smoothCochainSheafComplexNat :
    CochainComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) ℕ :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (smoothCochainPresheafComplex (d := d) (Y := Y))

@[simp]
lemma smoothCochainSheafComplexNat_d (n : ℕ) :
    (smoothCochainSheafComplexNat (d := d) (Y := Y)).d n (n + 1) =
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).map
        (smoothCochainCoboundary (d := d) (Y := Y) n) := by
  simp [smoothCochainSheafComplexNat]

/-- On a hereditarily paracompact Hausdorff space, every term of the sheafified smooth
cochain complex is flasque. -/
instance smoothCochainSheaf_isFlasque_of_opens_paracompact [T2Space Y]
    [∀ V : Opens Y, ParacompactSpace V] (n : ℕ) :
    TopCat.Sheaf.IsFlasque ((smoothCochainSheafComplexNat (d := d) (Y := Y)).X n) := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := smoothCochainPresheaf (d := d) (Y := Y) n
  let e : J.sheafify P ≅ CategoryTheory.sheafify J P :=
    plusPlusIsoSheafify J AddCommGrpCat P
  change TopCat.Presheaf.IsFlasque (CategoryTheory.sheafify J P)
  let : TopCat.Presheaf.IsFlasque (J.sheafify P) :=
    smoothCochainPlusPlus_isFlasque (n := n)
  exact presheaf_isFlasque_of_iso e

/-- The integer-indexed complex of sheaves of smooth singular cochains. Abbreviation so the
extension computations are directly applicable. -/
noncomputable abbrev smoothCochainSheafComplexInt :
    CochainComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) ℤ :=
  (smoothCochainSheafComplexNat (d := d) (Y := Y)).extend ComplexShape.embeddingUpNat

instance smoothCochainSheafInt_isFlasque [T2Space Y]
    [∀ V : Opens Y, ParacompactSpace V] (n : ℤ) :
    TopCat.Sheaf.IsFlasque ((smoothCochainSheafComplexInt (d := d) (Y := Y)).X n) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hn⟩
    rw [← hk]
    haveI : ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y)).obj
        ((smoothCochainSheafComplexNat (d := d) (Y := Y)).X k)).IsFlasque :=
      smoothCochainSheaf_isFlasque_of_opens_paracompact k
    exact presheaf_isFlasque_of_iso
      ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y)).mapIso
        (HomologicalComplex.extendXIso _ _ rfl).symm)
  · have hz : IsZero ((smoothCochainSheafComplexInt (d := d) (Y := Y)).X n) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun k hk => by
        rw [ComplexShape.embeddingUpNat_f] at hk
        omega)
    haveI := hz
    refine ⟨fun {U V} i => ⟨?_⟩⟩
    intro Z g h _
    haveI : (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y)).PreservesZeroMorphisms :=
      ⟨fun X Y => by ext W x; rfl⟩
    haveI : ((evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat).obj V).PreservesZeroMorphisms :=
      ⟨fun X Y => by simp⟩
    have hzV : IsZero (((smoothCochainSheafComplexInt (d := d) (Y := Y)).X n).obj.obj V) :=
      Stacks.Limits.isZero_obj_of_isZero ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y)) ⋙
        (evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat).obj V) hz
    rw [hzV.eq_zero_of_src g, hzV.eq_zero_of_src h]

/-- The sheafified smooth zero-cochain augmentation: sheafification of the presheaf
augmentation. -/
noncomputable def constantsToSmoothCochainZeroSheaf :
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
        𝓒ᵖ(TopCat.of Y; ℂ) ⟶
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
        (smoothCochainPresheaf (d := d) (Y := Y) 0) :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).map
    (constantsToSmoothCochainZero (d := d) (Y := Y))

/-- The sheafified smooth zero-cochain augmentation is the sheafification of the presheaf
augmentation. -/
lemma constantsToSmoothCochainZeroSheaf_eq :
    constantsToSmoothCochainZeroSheaf (d := d) (Y := Y) =
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).map
        (constantsToSmoothCochainZero (d := d) (Y := Y)) := by
  rw [constantsToSmoothCochainZeroSheaf.eq_def]

lemma constantsToSmoothCochainZeroSheaf_comp_coboundary :
    constantsToSmoothCochainZeroSheaf (d := d) (Y := Y) ≫
      (smoothCochainSheafComplexNat (d := d) (Y := Y)).d 0 1 = 0 := by
  rw [smoothCochainSheafComplexNat_d, constantsToSmoothCochainZeroSheaf,
    ← Functor.map_comp, constantsToSmoothCochainZero_comp_coboundary, Functor.map_zero]

/-- The augmentation from the constant sheaf to the sheafified smooth singular cochains:
the degree-zero augmentation packaged as a cochain map. -/
noncomputable def constantsToSmoothCochainSheafComplexNat :
    (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y))).obj
        𝓒(TopCat.of Y; ℂ) ⟶ smoothCochainSheafComplexNat (d := d) (Y := Y) :=
  (CochainComplex.fromSingle₀Equiv (smoothCochainSheafComplexNat (d := d) (Y := Y))
    𝓒(TopCat.of Y; ℂ)).symm
      ⟨constantsToSmoothCochainZeroSheaf (d := d) (Y := Y), by
        rw [smoothCochainSheafComplexNat_d]
        exact constantsToSmoothCochainZeroSheaf_comp_coboundary⟩

/-- The integer-indexed augmentation from the constant complex to smooth singular cochains:
the extension by zero of the nonnegative augmentation. -/
noncomputable def constantsToSmoothCochainSheafComplexInt :
    ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y))).obj
        𝓒(TopCat.of Y; ℂ)).extend ComplexShape.embeddingUpNat ⟶
      smoothCochainSheafComplexInt (d := d) (Y := Y) :=
  HomologicalComplex.extendMap (constantsToSmoothCochainSheafComplexNat (d := d) (Y := Y))
    ComplexShape.embeddingUpNat

/-- The degree-zero component of the sheafified smooth augmentation is the zero-cochain
augmentation. -/
lemma constantsToSmoothCochainSheafComplexNat_f_zero :
    (constantsToSmoothCochainSheafComplexNat (d := d) (Y := Y)).f 0 =
      constantsToSmoothCochainZeroSheaf (d := d) (Y := Y) := by
  rw [constantsToSmoothCochainSheafComplexNat.eq_def]
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The integer-indexed augmentation is the extension by zero of the nonnegative one. -/
lemma constantsToSmoothCochainSheafComplexInt_eq :
    constantsToSmoothCochainSheafComplexInt (d := d) (Y := Y) =
      HomologicalComplex.extendMap (constantsToSmoothCochainSheafComplexNat (d := d) (Y := Y))
        ComplexShape.embeddingUpNat := by
  rw [constantsToSmoothCochainSheafComplexInt.eq_def]

/-- Restriction from continuous to smooth singular cochain sheaves, in nonnegative degrees:
the sheafification of the presheaf restriction. -/
noncomputable def continuousToSmoothCochainSheafComplexNat :
    AlgebraicTopology.Singular.singularCochainSheafComplex ℂ (TopCat.of Y) ⟶
      smoothCochainSheafComplexNat (d := d) (Y := Y) :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).map (continuousToSmoothCochainPresheafComplexMap (d := d) (Y := Y))

/-- Restriction from continuous to smooth singular cochain sheaves, integer-indexed: the
extension by zero of the nonnegative restriction. -/
noncomputable def continuousToSmoothCochainSheafComplexInt :
    (AlgebraicTopology.Singular.singularCochainSheafComplex ℂ (TopCat.of Y)).extend
        ComplexShape.embeddingUpNat ⟶
      smoothCochainSheafComplexInt (d := d) (Y := Y) :=
  HomologicalComplex.extendMap (continuousToSmoothCochainSheafComplexNat (d := d) (Y := Y))
    ComplexShape.embeddingUpNat

/-- Components of the restriction from continuous to smooth singular cochain sheaves. -/
@[simp] lemma continuousToSmoothCochainSheafComplexNat_f (n : ℕ) :
    (continuousToSmoothCochainSheafComplexNat (d := d) (Y := Y)).f n =
      (presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).map
        (continuousToSmoothCochainPresheafMap (d := d) (Y := Y) n) := by
  rw [continuousToSmoothCochainSheafComplexNat.eq_def]
  simp only [Functor.mapHomologicalComplex_map_f, continuousToSmoothCochainPresheafComplexMap_f]
  rfl

/-- The integer-indexed restriction is the extension by zero of the nonnegative one. -/
lemma continuousToSmoothCochainSheafComplexInt_eq :
    continuousToSmoothCochainSheafComplexInt (d := d) (Y := Y) =
      HomologicalComplex.extendMap (continuousToSmoothCochainSheafComplexNat (d := d) (Y := Y))
        ComplexShape.embeddingUpNat := by
  rw [continuousToSmoothCochainSheafComplexInt.eq_def]

open HomologicalComplex

instance forgetPreservesZeroMorphisms :
    (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y)).PreservesZeroMorphisms :=
  ⟨fun X Y => by ext W x; rfl⟩

instance evaluationPreservesZeroMorphisms (V : (Opens (TopCat.of Y))ᵒᵖ) :
    ((evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat).obj V).PreservesZeroMorphisms :=
  ⟨fun X Y => by simp⟩

/-- Smooth singular chains on `Y`, as a chain complex of complex vector spaces. Abbreviation
so the dual cochain computations are directly applicable. -/
noncomputable abbrev smoothChainsYComplex :
    ChainComplex (ModuleCat.{0} ℂ) ℕ :=
  (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) Y : SSet).chainComplex (ModuleCat.of ℂ ℂ)

/-- Global smooth singular cochains on `Y`. Abbreviation so differential computations are
directly applicable. -/
noncomputable abbrev smoothGlobalCochainComplex :
    CochainComplex (ModuleCat.{0} ℂ) ℕ :=
  ChainComplex.linearYonedaObj (smoothChainsYComplex (d := d) (Y := Y)) ℂ (ModuleCat.of ℂ ℂ)

/-- The unit of sheafification on the smooth cochain presheaf complex, landing in the
forgotten sheafified complex. -/
noncomputable def smoothSheafificationUnit :
    smoothCochainPresheafComplex (d := d) (Y := Y) ⟶
      ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (smoothCochainSheafComplexNat (d := d) (Y := Y)) :=
  (NatTrans.mapHomologicalComplex
    (CategoryTheory.sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
      AddCommGrpCat).unit (ComplexShape.up ℕ)).app
        (smoothCochainPresheafComplex (d := d) (Y := Y))

/-- The degree-`n` isomorphism between global smooth cochains on the top open and on `Y`,
given by precomposition with the inclusion of simplices. -/
noncomputable def smoothGlobalIsoEvalTopComponent (n : ℕ) :
    (((forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (smoothGlobalCochainComplex (d := d) (Y := ↥(⊤ : Opens Y)))).X n ≅
      (((forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (smoothGlobalCochainComplex (d := d) (Y := Y))).X n where
  hom := AddCommGrpCat.ofHom {
    toFun := fun τ => ModuleCat.ofHom
      (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
          ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).f n).hom.dualMap
        (ModuleCat.Hom.hom τ))
    map_zero' := by apply ModuleCat.Hom.ext; ext x; rfl
    map_add' := fun τ σ => by apply ModuleCat.Hom.ext; ext x; rfl }
  inv := AddCommGrpCat.ofHom {
    toFun := fun σ => ModuleCat.ofHom
      (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).f n).hom.dualMap
        (ModuleCat.Hom.hom σ))
    map_zero' := by apply ModuleCat.Hom.ext; ext x; rfl
    map_add' := fun σ₁ σ₂ => by apply ModuleCat.Hom.ext; ext x; rfl }
  hom_inv_id := by
    have hC : (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)) ≫
        (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
          ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)) = 𝟙 _ := by
      show ((SSet.chainComplexFunctor _).obj (ModuleCat.of ℂ ℂ)).map _ ≫
          ((SSet.chainComplexFunctor _).obj (ModuleCat.of ℂ ℂ)).map _ = 𝟙 _
      rw [← Functor.map_comp, ← TauCeti.smoothSingularSubcomplexMap_comp]
      have hid : (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y))) ∘
          (Subtype.val : ↥(⊤ : Opens Y) → Y) = id := funext fun y => rfl
      simp only [hid, TauCeti.smoothSingularSubcomplexMap_id, CategoryTheory.Functor.map_id]
    have hcomp : (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
          ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).f n).hom).comp
        (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).f n).hom) =
        LinearMap.id :=
      congrArg (fun F => ((F.f n).hom)) hC
    ext τ
    apply ModuleCat.Hom.ext
    show ((((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).f n).hom.dualMap).comp
        (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
          ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).f n).hom.dualMap)
        (ModuleCat.Hom.hom τ) = ModuleCat.Hom.hom τ)
    rw [LinearMap.dualMap_comp_dualMap, hcomp]
    simp only [LinearMap.dualMap_id, LinearMap.id_apply]
  inv_hom_id := by
    have hC : (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
          ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)) ≫
        (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)) = 𝟙 _ := by
      show ((SSet.chainComplexFunctor _).obj (ModuleCat.of ℂ ℂ)).map _ ≫
          ((SSet.chainComplexFunctor _).obj (ModuleCat.of ℂ ℂ)).map _ = 𝟙 _
      rw [← Functor.map_comp, ← TauCeti.smoothSingularSubcomplexMap_comp]
      have hid : (Subtype.val : ↥(⊤ : Opens Y) → Y) ∘
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y))) = _root_.id := funext fun y => rfl
      simp only [hid, TauCeti.smoothSingularSubcomplexMap_id, CategoryTheory.Functor.map_id]
    have hcomp : (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).f n).hom).comp
        (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
          ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).f n).hom) =
        LinearMap.id :=
      congrArg (fun F => ((F.f n).hom)) hC
    ext τ
    apply ModuleCat.Hom.ext
    show ((((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
          ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).f n).hom.dualMap).comp
        (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
          (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).f n).hom.dualMap)
        (ModuleCat.Hom.hom τ) = ModuleCat.Hom.hom τ)
    rw [LinearMap.dualMap_comp_dualMap, hcomp]
    simp only [LinearMap.dualMap_id, LinearMap.id_apply]

/-- The isomorphism between global smooth cochain complexes on the top open and on `Y`. -/
noncomputable def smoothGlobalIsoEvalTop :
    (((forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (smoothGlobalCochainComplex (d := d) (Y := ↥(⊤ : Opens Y)))) ≅
      (((forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (smoothGlobalCochainComplex (d := d) (Y := Y))) where
  hom :=
    { f := fun n => (smoothGlobalIsoEvalTopComponent (d := d) (Y := Y) n).hom
      comm' := by
        intro i j hij
        subst hij
        ext τ
        apply ModuleCat.Hom.ext
        show ((((smoothChainsYComplex (d := d) (Y := Y)).d (i + 1) i).hom.dualMap).comp
            (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
              (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
              ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).f i).hom.dualMap)
            (ModuleCat.Hom.hom τ) =
          ((((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
              (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
              ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).f (i + 1)).hom.dualMap).comp
            ((((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) ↥(⊤ : Opens Y) : SSet).chainComplex
              (ModuleCat.of ℂ ℂ)).d (i + 1) i).hom.dualMap) (ModuleCat.Hom.hom τ)))
        rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
        exact congrArg (fun h => h.dualMap (ModuleCat.Hom.hom τ))
          (congrArg ModuleCat.Hom.hom ((SSet.chainComplexMap
            (TauCeti.smoothSingularSubcomplexMap (fun y : Y => (⟨y, Set.mem_univ y⟩ : ↥(⊤ : Opens Y)))
              ((ContMDiff.subtypeVal_comp_iff ⊤ _).mp contMDiff_id)) (ModuleCat.of ℂ ℂ)).comm
              (i + 1) i)).symm }
  inv :=
    { f := fun n => (smoothGlobalIsoEvalTopComponent (d := d) (Y := Y) n).inv
      comm' := by
        intro i j hij
        subst hij
        ext τ
        apply ModuleCat.Hom.ext
        show (((((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) ↥(⊤ : Opens Y) : SSet).chainComplex
              (ModuleCat.of ℂ ℂ)).d (i + 1) i).hom.dualMap).comp
            (((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
              (Subtype.val : ↥(⊤ : Opens Y) → Y)
              (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).f i).hom.dualMap)
            (ModuleCat.Hom.hom τ) =
          ((((SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap
              (Subtype.val : ↥(⊤ : Opens Y) → Y)
              (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).f (i + 1)).hom.dualMap).comp
            (((smoothChainsYComplex (d := d) (Y := Y)).d (i + 1) i).hom.dualMap)
            (ModuleCat.Hom.hom τ)))
        rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap]
        exact congrArg (fun h => h.dualMap (ModuleCat.Hom.hom τ))
          (congrArg ModuleCat.Hom.hom ((SSet.chainComplexMap
            (TauCeti.smoothSingularSubcomplexMap (Subtype.val : ↥(⊤ : Opens Y) → Y)
              (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤))) (ModuleCat.of ℂ ℂ)).comm
              (i + 1) i)).symm }
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (smoothGlobalIsoEvalTopComponent (d := d) (Y := Y) n).hom_inv_id
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (smoothGlobalIsoEvalTopComponent (d := d) (Y := Y) n).inv_hom_id

/-- A smooth simplex on `U` whose image lies in `V ≤ U` factors through `V`. -/
lemma exists_smoothOpenSimplex_of_range_subset {U V : Opens Y} (hVU : V ≤ U) {n : ℕ}
    (ρ : smoothOpenSimplex (d := d) (.op U) n)
    (hρ : ∀ z, ((TauCeti.SmoothSimplex.toContinuousMap ρ z : U) : Y) ∈ V) :
    ∃ σ : smoothOpenSimplex (d := d) (.op V) n,
      smoothOpenSimplexMap (d := d) (homOfLE hVU).op n σ = ρ := by
  classical
  set ρY : C(TauCeti.fullSimplex n, Y) :=
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, Y)).comp
      (TauCeti.SmoothSimplex.toContinuousMap ρ) with hρYdef
  set f : C(TauCeti.fullSimplex n, V) :=
    ⟨fun z => (⟨ρY z, hρ z⟩ : V), ρY.continuous.subtype_mk (fun z => hρ z)⟩ with hfdef
  have hf : TauCeti.ContMDiffOnSubset 𝓘(ℝ, Fin d → ℂ) ∞ f := by
    apply (TauCeti.ContMDiffOnSubset.subtypeVal_comp_iff (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞)).mp
    exact (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := U)).comp_contMDiffOnSubset
      (TauCeti.SmoothSimplex.contMDiffOnSubset_toContinuousMap ρ)
  refine ⟨TauCeti.SmoothSimplex.mk f hf, ?_⟩
  apply TauCeti.SmoothSimplex.ext
  intro z
  simp only [smoothOpenSimplexMap,
    TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app,
    TauCeti.SmoothSimplex.toContinuousMap_mk, ContinuousMap.comp_apply, hfdef,
    ContinuousMap.coe_mk]
  apply Subtype.ext
  exact rfl

/-- A smooth cocycle on `U` vanishing after restriction to the members of a covering family
by open subsets of `U` is a coboundary with a primitive vanishing on the same family:
dualize the small-chain homotopy equivalence for that cover. -/
lemma exists_smoothCochain_primitive_of_locally_zero {U : Opens Y} {n : ℕ}
    (τ : smoothOpenCochains (d := d) (.op U) (n + 1))
    (hτ : (smoothCochainCoboundary (d := d) (Y := Y) (n + 1)).app (.op U) τ = 0)
    (hloc : ∀ x : U, ∃ V : Opens Y, ∃ _hVU' : V ≤ U, (x : Y) ∈ V ∧
      (smoothCochainPresheaf (d := d) (Y := Y) (n + 1)).map (homOfLE _hVU').op τ = 0) :
    ∃ ψ : smoothOpenCochains (d := d) (.op U) n,
      (smoothCochainCoboundary (d := d) (Y := Y) n).app (.op U) ψ = τ ∧
      ∀ x : U, ∃ V : Opens Y, ∃ _hVU' : V ≤ U, (x : Y) ∈ V ∧
        (smoothCochainPresheaf (d := d) (Y := Y) n).map (homOfLE _hVU').op ψ = 0 := by
  classical
  choose V hVU hxV hτV using hloc
  set CU : ChainComplex (ModuleCat.{0} ℂ) ℕ :=
    (smoothOpenChainComplexFunctor (d := d)).obj U with hCUdef
  set τlin : ↥(CU.X (n + 1)) →ₗ[ℂ] ℂ := τ with hτlindef
  set Uc : U → Set U := fun x => Subtype.val ⁻¹' (V x : Set Y) with hUcdef
  have hUcopen : ∀ x : U, IsOpen (Uc x) := fun x => (V x).isOpen.preimage continuous_subtypeVal
  have hUccover : ⋃ x, Uc x = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x, hxV x⟩
  set S := TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U with hSdef
  set incl : (S ⊓ (TopCat.of U).smallSingularSubcomplex Uc).toSSet ⟶ S.toSSet :=
    SSet.Subcomplex.homOfLE (inf_le_left : S ⊓ (TopCat.of U).smallSingularSubcomplex Uc ≤ S)
    with hincldef
  haveI : S.IsAffineStable :=
    inferInstanceAs (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U).IsAffineStable
  set hsub := TauCeti.subcomplexSubdivisionHomotopy (ModuleCat.of ℂ ℂ) S with hhsubdef
  have hτfun : ∀ (ρ : smoothOpenSimplex (d := d) (.op U) (n + 1)) (x : U),
      (∀ z, ((TauCeti.SmoothSimplex.toContinuousMap ρ z : U) : Y) ∈ V x) →
      smoothSingularCochainToSimplexFunction (d := d) (.op U) (n + 1) τ ρ = 0 := by
    intro ρ x hρ
    obtain ⟨σ, hσ⟩ := exists_smoothOpenSimplex_of_range_subset (hVU x) ρ hρ
    have h0 := congrFun (congrArg
      (smoothSingularCochainToSimplexFunction (d := d) (.op (V x)) (n + 1)) (hτV x)) σ
    rw [smoothSingularCochainToSimplexFunction_naturality] at h0
    simp only [Function.comp_apply, map_zero, Pi.zero_apply] at h0
    rw [hσ] at h0
    exact h0
  have hτcoc : τlin.comp (CU.d (n + 2) (n + 1)).hom = 0 := by
    have h0 : (CU.d (n + 2) (n + 1)).hom.dualMap τlin = 0 := hτ
    rwa [LinearMap.dualMap_apply'] at h0
  have hτsmall : τlin.comp ((SSet.chainComplexMap incl (ModuleCat.of ℂ ℂ)).f (n + 1)).hom = 0 := by
    have hM : ModuleCat.ofHom (τlin.comp ((SSet.chainComplexMap incl (ModuleCat.of ℂ ℂ)).f
        (n + 1)).hom) = 0 := by
      refine Limits.Sigma.hom_ext _ _ fun σ => ?_
      change ((S ⊓ (TopCat.of U).smallSingularSubcomplex Uc).toSSet.ιChainComplex σ ≫
          (SSet.chainComplexMap incl (ModuleCat.of ℂ ℂ)).f (n + 1)) ≫ ModuleCat.ofHom τlin =
        (S ⊓ (TopCat.of U).smallSingularSubcomplex Uc).toSSet.ιChainComplex σ ≫ 0
      rw [SSet.ι_chainComplexMap_f]
      have h2 : σ.val ∈ ((TopCat.of U).smallSingularSubcomplex Uc).obj _ := σ.property.2
      obtain ⟨x, hx⟩ := (TopCat.mem_smallSingularSubcomplex_iff _ _ _).mp h2
      apply ModuleCat.Hom.ext
      apply LinearMap.ext
      intro y
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply]
      rw [show y = y • (1 : ℂ) by simp]
      simp only [map_smul]
      have hρ : ∀ z, ((TauCeti.SmoothSimplex.toContinuousMap (incl.app _ σ) z : U) : Y) ∈ V x := by
        intro z
        rw [TauCeti.SmoothSimplex.toContinuousMap_apply]
        exact hx ⟨TauCeti.fullSimplexEquivStdSimplex (n + 1) z, rfl⟩
      have e1 : ((S.toSSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) (incl.app _ σ) ≫
          ModuleCat.ofHom τlin).hom' 1 =
          smoothSingularCochainToSimplexFunction (d := d) (.op U) (n + 1) τ (incl.app _ σ) := rfl
      have e2 : (((S ⊓ (TopCat.of U).smallSingularSubcomplex Uc).toSSet).ιChainComplex
          (R := ModuleCat.of ℂ ℂ) σ ≫ (0 : _ ⟶ ModuleCat.of ℂ ℂ)).hom' 1 = 0 := rfl
      rw [e1, e2, hτfun _ x hρ]
    exact LinearMap.ext fun x => ConcreteCategory.congr_hom hM x
  have hs : ∀ m : ℕ, ∀ f ∈ TauCeti.chainRange (ModuleCat.of ℂ ℂ) incl m,
      f ≫ (TauCeti.subcomplexSubdivisionChainMap (ModuleCat.of ℂ ℂ) S).f m ∈
        TauCeti.chainRange (ModuleCat.of ℂ ℂ) incl m :=
    fun _ _ hf => by
      simpa only [TauCeti.subcomplexSubdivisionChainMap_f] using
        TauCeti.comp_subcomplexSubdivisionX_mem_chainRange inf_le_left hf
  have hh : ∀ m : ℕ, ∀ f ∈ TauCeti.chainRange (ModuleCat.of ℂ ℂ) incl m,
      f ≫ hsub.hom m (m + 1) ∈ TauCeti.chainRange (ModuleCat.of ℂ ℂ) incl (m + 1) :=
    fun _ _ hf => by
      simpa only [hhsubdef, TauCeti.subcomplexSubdivisionHomotopy_hom] using
        TauCeti.comp_subcomplexPrismX_mem_chainRange inf_le_left hf
  have hfin : ∀ m : ℕ, ∀ σ : (S : SSet) _⦋m⦌,
      ∃ k, (S.toSSet).ιChainComplex σ ≫
        (End.of (TauCeti.subcomplexSubdivisionChainMap (ModuleCat.of ℂ ℂ) S) ^ k).asHom.f m ∈
        TauCeti.chainRange (ModuleCat.of ℂ ℂ) incl m :=
    fun _ σ => TauCeti.exists_ιChainComplex_comp_subcomplexSubdivisionChainMap_pow_mem_chainRange
      (ModuleCat.of ℂ ℂ) S Uc hUcopen hUccover σ
  have hcomm : ∀ σ : smoothOpenSimplex (d := d) (.op U) (n + 1),
      τlin ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1) =
        (τlin.comp (TauCeti.subdivisionApproxHom (ModuleCat.of ℂ ℂ) incl hsub n (n + 1)).hom)
          ((CU.d (n + 1) n).hom ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1)) := by
    intro σ
    have hcomm0 := TauCeti.subdivisionApprox_f (R := ModuleCat.of ℂ ℂ) (i := incl) (h := hsub)
      (n + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm0
    have hcomm1 := DFunLike.congr_fun (congrArg (fun f => τlin.comp f.hom) hcomm0)
      ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1)
    simp only [LinearMap.comp_apply, ModuleCat.hom_sub, ModuleCat.hom_add, ModuleCat.hom_id,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, ModuleCat.hom_comp,
      map_sub, map_add] at hcomm1
    have hz1 : τlin (((TauCeti.subdivisionApprox (ModuleCat.of ℂ ℂ) incl hsub).f (n + 1)).hom
        ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1)) = 0 := by
      obtain ⟨g, hg⟩ := (TauCeti.mem_chainRange_iff _).mp
        (TauCeti.ιChainComplex_comp_subdivisionApprox_mem_chainRange hs hh hfin σ)
      have h2 := ConcreteCategory.congr_hom hg (1 : ℂ)
      simp only [ConcreteCategory.comp_apply] at h2
      rw [← h2]
      exact DFunLike.congr_fun hτsmall _
    have hz2 : τlin ((CU.d (n + 2) (n + 1)).hom
        ((TauCeti.subdivisionApproxHom (ModuleCat.of ℂ ℂ) incl hsub (n + 1) (n + 2)).hom
          ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1))) = 0 :=
      DFunLike.congr_fun hτcoc _
    rw [hz1, hz2, add_zero] at hcomm1
    exact sub_eq_zero.mp hcomm1.symm
  have hDsmall : ∀ (σ : smoothOpenSimplex (d := d) (.op U) n) (x : U),
      (∀ z, ((TauCeti.SmoothSimplex.toContinuousMap σ z : U) : Y) ∈ V x) →
      (S.toSSet.ιChainComplex σ) ≫
        TauCeti.subdivisionApproxHom (ModuleCat.of ℂ ℂ) incl hsub n (n + 1) = 0 := by
    intro σ x hσ
    have hmem : σ.val ∈ (S ⊓ (TopCat.of U).smallSingularSubcomplex Uc).obj _ :=
      ⟨σ.property, by
        rw [TopCat.mem_smallSingularSubcomplex_iff]
        refine ⟨x, ?_⟩
        rintro w ⟨z, rfl⟩
        have hz := hσ ((TauCeti.fullSimplexEquivStdSimplex n).symm z)
        rw [TauCeti.SmoothSimplex.toContinuousMap_apply] at hz
        simpa only [hUcdef, Set.mem_preimage, Homeomorph.apply_symm_apply, SetLike.mem_coe] using hz⟩
    set σL : ((S ⊓ (TopCat.of U).smallSingularSubcomplex Uc).toSSet) _⦋n⦌ := ⟨σ.val, hmem⟩ with hσLdef
    have hσeq : incl.app _ σL = σ := by
      apply Subtype.ext
      exact rfl
    rw [TauCeti.ιChainComplex_subdivisionApproxHom, ← hσeq,
      TauCeti.subdivisionDepth_app_eq_zero]
    simp [Homotopy.idPow_hom]
  set ψlin : ↥(CU.X n) →ₗ[ℂ] ℂ :=
    τlin.comp (TauCeti.subdivisionApproxHom (ModuleCat.of ℂ ℂ) incl hsub n (n + 1)).hom with
    hψlindef
  set ψfun : smoothOpenSimplex (d := d) (.op U) n → ℂ :=
    fun σ => ψlin ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1) with hψfundef
  set ψ : smoothOpenCochains (d := d) (.op U) n :=
    smoothSingularCochainOfSimplexFunction (d := d) (.op U) n ψfun with hψdef
  have hψhom : (ψ : ↥(CU.X n) →ₗ[ℂ] ℂ) = ψlin := by
    have hM : ModuleCat.ofHom (ψ : ↥(CU.X n) →ₗ[ℂ] ℂ) = ModuleCat.ofHom ψlin := by
      refine Limits.Sigma.hom_ext _ _ fun σ => ?_
      apply ModuleCat.Hom.ext
      apply LinearMap.ext
      intro y
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [show y = y • (1 : ℂ) by simp]
      simp only [map_smul]
      show y • smoothSingularCochainToSimplexFunction (d := d) (.op U) n ψ σ =
        y • ψlin ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1)
      congr 1
      rw [hψdef, smoothSingularCochainToSimplexFunction_ofFunction]
    exact congrArg ModuleCat.Hom.hom hM
  refine ⟨ψ, ?_, ?_⟩
  · apply (smoothSingularCochainEquivSimplexFunction (d := d) (.op U) (n + 1)).injective
    ext σ
    simp only [smoothSingularCochainEquivSimplexFunction_apply]
    show (ψ : ↥(CU.X n) →ₗ[ℂ] ℂ)
        ((CU.d (n + 1) n).hom ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1)) =
      τlin ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom 1)
    rw [hψhom]
    exact (hcomm σ).symm
  · intro x
    refine ⟨V x, hVU x, hxV x, ?_⟩
    apply (smoothSingularCochainEquivSimplexFunction (d := d) (.op (V x)) n).injective
    ext σV
    simp only [smoothSingularCochainEquivSimplexFunction_apply, map_zero, Pi.zero_apply]
    rw [smoothSingularCochainToSimplexFunction_naturality]
    simp only [Function.comp_apply]
    show (ψ : ↥(CU.X n) →ₗ[ℂ] ℂ)
      ((S.toSSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) (smoothOpenSimplexMap (d := d) (homOfLE (hVU x)).op n σV)).hom 1) = 0
    rw [hψhom]
    have hrange : ∀ z, ((TauCeti.SmoothSimplex.toContinuousMap
        (smoothOpenSimplexMap (d := d) (homOfLE (hVU x)).op n σV) z : U) : Y) ∈ V x := by
      intro z
      simp only [smoothOpenSimplexMap,
        TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app,
        ContinuousMap.comp_apply]
      exact (TauCeti.SmoothSimplex.toContinuousMap σV z).property
    have h0 := ConcreteCategory.congr_hom (hDsmall _ x hrange) 1
    simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h0
    simp only [hψlindef, LinearMap.comp_apply, h0, map_zero]

/-- A closed smooth singular cochain of positive degree on a star-convex open subset of
the model space has a primitive there, by dualizing the smooth-to-continuous chain
homotopy equivalence. -/
lemma exists_smoothCochain_primitive_of_starConvex
    (B : TopologicalSpace.Opens (Fin d → ℂ)) (c : Fin d → ℂ)
    (hB : StarConvex ℝ c B) (hc : c ∈ B) (n : ℕ)
    (τ : smoothOpenCochains (d := d) (Y := Fin d → ℂ) (.op B) (n + 1))
    (hτ : (smoothCochainCoboundary (d := d) (Y := Fin d → ℂ) (n + 1)).app (.op B) τ = 0) :
    ∃ ψ : smoothOpenCochains (d := d) (Y := Fin d → ℂ) (.op B) n,
      (smoothCochainCoboundary (d := d) (Y := Fin d → ℂ) n).app (.op B) ψ = τ := by
  let Csm := (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
    (ModuleCat.of ℂ ℂ)
  let Cct := (TopCat.toSSet.obj (TopCat.of B)).chainComplex (ModuleCat.of ℂ ℂ)
  have hB' : StarConvex ℝ c (𝓘(ℝ, Fin d → ℂ) '' B) := by simpa using hB
  let e := TauCeti.smoothSingularChainHomotopyEquivOfStarConvex (I := 𝓘(ℝ, Fin d → ℂ))
    (U := B) (c := c) (ModuleCat.of ℂ ℂ) hB'
  have hτcoc : τ.comp (Csm.d (n + 2) (n + 1)).hom = 0 := by
    have h0 : ((Csm.d (n + 2) (n + 1)).hom.dualMap) τ = 0 := hτ
    rwa [LinearMap.dualMap_apply'] at h0
  let σ : Module.Dual ℂ (Cct.X (n + 1)) := τ.comp (e.inv.f (n + 1)).hom
  have hσcoc : σ.comp (Cct.d (n + 2) (n + 1)).hom = 0 := by
    have hcomm := congrArg ModuleCat.Hom.hom (e.inv.comm (n + 2) (n + 1))
    simp only [ModuleCat.hom_comp] at hcomm
    calc σ.comp (Cct.d (n + 2) (n + 1)).hom
        = τ.comp ((e.inv.f (n + 1)).hom.comp (Cct.d (n + 2) (n + 1)).hom) := by
          rw [LinearMap.comp_assoc]
      _ = τ.comp ((Csm.d (n + 2) (n + 1)).hom.comp (e.inv.f (n + 2)).hom) := by rw [hcomm]
      _ = (τ.comp (Csm.d (n + 2) (n + 1)).hom).comp (e.inv.f (n + 2)).hom := by
          rw [LinearMap.comp_assoc]
      _ = 0 := by rw [hτcoc, LinearMap.zero_comp]
  haveI : ContractibleSpace B := StarConvex.contractibleSpace hB ⟨c, hc⟩
  have hσker : σ ∈ LinearMap.ker (Cct.d (n + 2) (n + 1)).hom.dualMap := by
    rw [LinearMap.mem_ker, LinearMap.dualMap_apply']
    exact hσcoc
  have hrange : LinearMap.range (Cct.d (n + 1) n).hom.dualMap =
      LinearMap.ker (Cct.d (n + 2) (n + 1)).hom.dualMap :=
    AlgebraicTopology.singularChain_dual_range_eq_ker_of_contractible ℂ B n
  rw [← hrange] at hσker
  obtain ⟨ψct, hψct⟩ := hσker
  rw [LinearMap.dualMap_apply'] at hψct
  have hψct' : ψct.comp (Cct.d (n + 1) n).hom = σ := hψct
  have hcomm := e.homotopyHomInvId.comm (n + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hcomm
  have hτeq : τ.comp ((e.hom ≫ e.inv).f (n + 1)).hom =
      (τ.comp (e.homotopyHomInvId.hom n (n + 1)).hom).comp (Csm.d (n + 1) n).hom + τ := by
    have h2 := congrArg (fun f => τ.comp f.hom) hcomm
    simp only [ModuleCat.hom_comp, ModuleCat.hom_add, HomologicalComplex.comp_f,
      HomologicalComplex.id_f] at h2
    rw [LinearMap.comp_add, LinearMap.comp_add] at h2
    have hprev : τ.comp ((Csm.d (n + 2) (n + 1)).hom.comp
        (e.homotopyHomInvId.hom (n + 1) (n + 2)).hom) = 0 := by
      rw [← LinearMap.comp_assoc, hτcoc, LinearMap.zero_comp]
    rw [hprev, add_zero] at h2
    simpa [LinearMap.comp_assoc] using h2
  have hσhom : σ.comp (e.hom.f (n + 1)).hom =
      (ψct.comp (e.hom.f n).hom).comp (Csm.d (n + 1) n).hom := by
    have hcomm2 := congrArg ModuleCat.Hom.hom (e.hom.comm (n + 1) n)
    simp only [ModuleCat.hom_comp] at hcomm2
    calc σ.comp (e.hom.f (n + 1)).hom
        = (ψct.comp (Cct.d (n + 1) n).hom).comp (e.hom.f (n + 1)).hom := by rw [← hψct']
      _ = ψct.comp ((Cct.d (n + 1) n).hom.comp (e.hom.f (n + 1)).hom) := by
          rw [LinearMap.comp_assoc]
      _ = ψct.comp ((e.hom.f n).hom.comp (Csm.d (n + 1) n).hom) := by rw [← hcomm2]
      _ = (ψct.comp (e.hom.f n).hom).comp (Csm.d (n + 1) n).hom := by
          rw [LinearMap.comp_assoc]
  refine ⟨ψct.comp (e.hom.f n).hom - τ.comp (e.homotopyHomInvId.hom n (n + 1)).hom, ?_⟩
  have hgoal : (ψct.comp (e.hom.f n).hom - τ.comp (e.homotopyHomInvId.hom n (n + 1)).hom).comp
      (Csm.d (n + 1) n).hom = τ := by
    rw [LinearMap.sub_comp, ← hσhom]
    have hLHS : σ.comp (e.hom.f (n + 1)).hom = τ.comp ((e.hom ≫ e.inv).f (n + 1)).hom := by
      show (τ.comp (e.inv.f (n + 1)).hom).comp (e.hom.f (n + 1)).hom = _
      rw [HomologicalComplex.comp_f]
      simp only [ModuleCat.hom_comp, LinearMap.comp_assoc]
    rw [hLHS, hτeq, add_sub_cancel_left]
  have h3 : ((Csm.d (n + 1) n).hom.dualMap)
      (ψct.comp (e.hom.f n).hom - τ.comp (e.homotopyHomInvId.hom n (n + 1)).hom) =
      (ψct.comp (e.hom.f n).hom - τ.comp (e.homotopyHomInvId.hom n (n + 1)).hom).comp
        (Csm.d (n + 1) n).hom := LinearMap.dualMap_apply' _ _
  rw [← h3] at hgoal
  exact hgoal

/-- A closed smooth zero-cochain on a star-convex open subset of the model space is
constant there, by dualizing the smooth-to-continuous chain homotopy equivalence. -/
lemma exists_eq_smul_smoothOpenZeroAugmentation_of_starConvex
    (B : TopologicalSpace.Opens (Fin d → ℂ)) (c : Fin d → ℂ)
    (hB : StarConvex ℝ c B) (hc : c ∈ B)
    (τ : smoothOpenCochains (d := d) (Y := Fin d → ℂ) (.op B) 0)
    (hτ : (smoothCochainCoboundary (d := d) (Y := Fin d → ℂ) 0).app (.op B) τ = 0) :
    ∃ r : ℂ, τ = r • (smoothOpenZeroAugmentation (d := d) (.op B)).hom := by
  let Csm := (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
    (ModuleCat.of ℂ ℂ)
  let Cct := (TopCat.toSSet.obj (TopCat.of B)).chainComplex (ModuleCat.of ℂ ℂ)
  have hB' : StarConvex ℝ c (𝓘(ℝ, Fin d → ℂ) '' B) := by simpa using hB
  let e := TauCeti.smoothSingularChainHomotopyEquivOfStarConvex (I := 𝓘(ℝ, Fin d → ℂ))
    (U := B) (c := c) (ModuleCat.of ℂ ℂ) hB'
  have hτcoc : τ.comp (Csm.d 1 0).hom = 0 := by
    have h0 : ((Csm.d 1 0).hom.dualMap) τ = 0 := hτ
    rwa [LinearMap.dualMap_apply'] at h0
  let σ : Module.Dual ℂ (Cct.X 0) := τ.comp (e.inv.f 0).hom
  have hσcoc : σ.comp (Cct.d 1 0).hom = 0 := by
    have hcomm := congrArg ModuleCat.Hom.hom (e.inv.comm 1 0)
    simp only [ModuleCat.hom_comp] at hcomm
    calc σ.comp (Cct.d 1 0).hom
        = τ.comp ((e.inv.f 0).hom.comp (Cct.d 1 0).hom) := by rw [LinearMap.comp_assoc]
      _ = τ.comp ((Csm.d 1 0).hom.comp (e.inv.f 1).hom) := by rw [hcomm]
      _ = (τ.comp (Csm.d 1 0).hom).comp (e.inv.f 1).hom := by rw [LinearMap.comp_assoc]
      _ = 0 := by rw [hτcoc, LinearMap.zero_comp]
  haveI : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp (hB.isPathConnected hc)
  obtain ⟨r, hr⟩ := AlgebraicTopology.Singular.exists_eq_smul_simplicialZeroAugmentation_of_connected
    ℂ (TopCat.toSSet.obj (TopCat.of B)) σ (by
      rw [LinearMap.dualMap_apply']
      exact hσcoc)
  have hcomm := e.homotopyHomInvId.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at hcomm
  have hτeq : τ.comp ((e.hom ≫ e.inv).f 0).hom = τ := by
    have h2 := congrArg (fun f => τ.comp f.hom) hcomm
    simp only [ModuleCat.hom_comp, ModuleCat.hom_add, HomologicalComplex.comp_f,
      HomologicalComplex.id_f] at h2
    rw [LinearMap.comp_add, LinearMap.comp_add, zero_add] at h2
    have hprev : τ.comp ((Csm.d 1 0).hom.comp (e.homotopyHomInvId.hom 0 1).hom) = 0 := by
      rw [← LinearMap.comp_assoc, hτcoc, LinearMap.zero_comp]
    rw [hprev] at h2
    simpa [HomologicalComplex.comp_f] using h2
  have hσhom : σ.comp (e.hom.f 0).hom = τ := by
    have hLHS : σ.comp (e.hom.f 0).hom = τ.comp ((e.hom ≫ e.inv).f 0).hom := by
      show (τ.comp (e.inv.f 0).hom).comp (e.hom.f 0).hom = _
      rw [HomologicalComplex.comp_f]
      simp only [ModuleCat.hom_comp, LinearMap.comp_assoc]
    rw [hLHS, hτeq]
  refine ⟨r, ?_⟩
  rw [← hσhom, ← hr]
  rw [← ModuleCat.hom_smul, ← ModuleCat.hom_smul, ← ModuleCat.hom_comp]
  apply ModuleCat.hom_ext_iff.mp
  apply SSet.chainComplex_hom_ext
  intro σ0
  have hhom : e.hom = SSet.chainComplexMap
      (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B).ι (ModuleCat.of ℂ ℂ) :=
    TauCeti.smoothSingularChainHomotopyEquivOfStarConvex_hom (ModuleCat.of ℂ ℂ) hB'
  rw [← Category.assoc, hhom, SSet.ι_chainComplexMap_f]
  simp
  congr 1
  rw [smoothOpenZeroAugmentation_eq]
  exact (ιChainComplex_comp_smoothSimplicialZeroAugmentation _ σ0).symm

/-- A point of an open subset of a smooth manifold has a chart-ball neighborhood
diffeomorphic, via the chart, to a star-convex ball in the model. -/
lemma exists_chartBall_data (x : Y) (U : TopologicalSpace.Opens Y) (hx : x ∈ U) :
    ∃ (V : TopologicalSpace.Opens Y) (B : TopologicalSpace.Opens (Fin d → ℂ)) (c : Fin d → ℂ)
      (f1 : B → V) (f2 : V → B),
      x ∈ V ∧ V ≤ U ∧ StarConvex ℝ c B ∧ c ∈ B ∧
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f1 ∧
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f2 ∧
      (∀ y, f2 (f1 y) = y) ∧ (∀ y, f1 (f2 y) = y) := by
  let e := extChartAt 𝓘(ℝ, Fin d → ℂ) x
  have hxsrc : x ∈ e.source := mem_extChartAt_source x
  have hopen : IsOpen (e '' ((U : Set Y) ∩ e.source)) :=
    IsOpen.image_extChartAt (U.isOpen.inter (isOpen_extChartAt_source x)) x
      Set.inter_subset_right
  obtain ⟨r, hr0, hrB⟩ := Metric.isOpen_iff.mp hopen (e x) ⟨x, ⟨hx, hxsrc⟩, rfl⟩
  set B : TopologicalSpace.Opens (Fin d → ℂ) :=
    ⟨Metric.ball (e x) r, Metric.isOpen_ball⟩ with hBdef
  have hBsubT : (B : Set (Fin d → ℂ)) ⊆ e.target := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hrB hy
    rw [← hzy]
    exact e.mapsTo hz.2
  set V : TopologicalSpace.Opens Y :=
    ⟨e.symm '' B, by
      rw [e.symm.image_eq_target_inter_inv_preimage hBsubT]
      exact isOpen_extChartAt_preimage' x Metric.isOpen_ball⟩ with hVdef
  have hVU : V ≤ U := by
    intro y hy
    obtain ⟨w, hwB, rfl⟩ := hy
    obtain ⟨z, hz, hzw⟩ := hrB hwB
    have hzz : e.symm w = z := by
      rw [← hzw]
      exact e.left_inv hz.2
    rw [hzz]
    exact hz.1
  have hxV : x ∈ V := ⟨e x, Metric.mem_ball_self hr0, e.left_inv hxsrc⟩
  let f1 : B → V := fun y => ⟨e.symm y, ⟨y, y.2, rfl⟩⟩
  have hf2val : ∀ y : V, e y ∈ B := by
    rintro ⟨y, w, hwB, rfl⟩
    rw [e.right_inv (hBsubT hwB)]
    exact hwB
  let f2 : V → B := fun y => ⟨e y, hf2val y⟩
  refine ⟨V, B, e x, f1, f2, hxV, hVU,
    (convex_ball _ _).starConvex (Metric.mem_ball_self hr0), Metric.mem_ball_self hr0,
    ?_, ?_, ?_, ?_⟩
  · rw [← TauCeti.ContMDiff.subtypeVal_comp_iff V f1]
    have hcomp : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
        (e.symm ∘ (Subtype.val : B → (Fin d → ℂ))) :=
      ContMDiffOn.comp_contMDiff (contMDiffOn_extChartAt_symm x)
        (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := B))
        (fun y => hBsubT y.2)
    exact hcomp
  · rw [← TauCeti.ContMDiff.subtypeVal_comp_iff B f2]
    have hcomp : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
        (e ∘ (Subtype.val : V → Y)) :=
      ContMDiffOn.comp_contMDiff (contMDiffOn_extChartAt (x := x))
        (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := V))
        (fun y => by
          obtain ⟨w, hwB, hw⟩ := y.2
          rw [← hw]
          exact (e.mapsTo_symm (hBsubT hwB)).1)
    exact hcomp
  · intro y
    apply Subtype.ext
    show e (e.symm y) = y
    exact e.right_inv (hBsubT y.2)
  · intro y
    apply Subtype.ext
    show e.symm (e y) = y
    obtain ⟨w, hwB, hw⟩ := y.2
    rw [← hw]
    exact e.left_inv (e.mapsTo_symm (hBsubT hwB))

/-- Transport data along a chart ball gives inverse smooth chain maps. -/
lemma chainComplexMap_comp_chartBall (x : Y) (U : TopologicalSpace.Opens Y) (hx : x ∈ U)
    (V : TopologicalSpace.Opens Y) (B : TopologicalSpace.Opens (Fin d → ℂ))
    (f1 : B → V) (f2 : V → B)
    (hf1 : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f1)
    (hf2 : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f2)
    (h12 : ∀ y, f1 (f2 y) = y) :
    SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f2 hf2) (ModuleCat.of ℂ ℂ) ≫
      SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f1 hf1) (ModuleCat.of ℂ ℂ) =
    𝟙 _ := by
  show ((SSet.chainComplexFunctor (ModuleCat ℂ)).obj (ModuleCat.of ℂ ℂ)).map
        (TauCeti.smoothSingularSubcomplexMap f2 hf2) ≫
      ((SSet.chainComplexFunctor (ModuleCat ℂ)).obj (ModuleCat.of ℂ ℂ)).map
        (TauCeti.smoothSingularSubcomplexMap f1 hf1) = 𝟙 _
  rw [← Functor.map_comp, ← TauCeti.smoothSingularSubcomplexMap_comp]
  have hid : TauCeti.smoothSingularSubcomplexMap (f1 ∘ f2) (hf1.comp hf2) =
      TauCeti.smoothSingularSubcomplexMap id contMDiff_id := by
    congr 1
    exact funext h12
  rw [hid, TauCeti.smoothSingularSubcomplexMap_id]
  simp

/-- Every closed smooth singular cochain of positive degree has a primitive on a smaller
neighborhood of any given point. -/
lemma exists_smoothCochain_primitive_locally (x : Y) (U : TopologicalSpace.Opens Y)
    (hx : x ∈ U) (n : ℕ)
    (φ : smoothOpenCochains (d := d) (.op U) (n + 1))
    (hφ : (smoothCochainCoboundary (d := d) (n + 1)).app (.op U) φ = 0) :
    ∃ (V : TopologicalSpace.Opens Y) (_hxV : x ∈ V) (i : V ⟶ U)
      (ψ : smoothOpenCochains (d := d) (.op V) n),
      (smoothCochainCoboundary (d := d) n).app (.op V) ψ =
        (smoothCochainPresheaf (d := d) (n + 1)).map i.op φ := by
  obtain ⟨V, B, c, f1, f2, hxV, hVU, hBstar, hcB, hf1, hf2, h21, h12⟩ :=
    exists_chartBall_data (d := d) x U hx
  let c1 := SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f1 hf1)
    (ModuleCat.of ℂ ℂ)
  let c2 := SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f2 hf2)
    (ModuleCat.of ℂ ℂ)
  have hcc : c2 ≫ c1 = 𝟙 _ :=
    chainComplexMap_comp_chartBall x U hx V B f1 f2 hf1 hf2 h12
  set φV : smoothOpenCochains (d := d) (.op V) (n + 1) :=
    (smoothCochainPresheaf (d := d) (n + 1)).map (homOfLE hVU).op φ with hφVdef
  have hφcomp : φ.comp ((smoothOpenChainComplexFunctor (d := d)).obj U |>.d (n + 2) (n + 1)).hom = 0 := by
    have h0 : (((smoothOpenChainComplexFunctor (d := d)).obj U |>.d (n + 2) (n + 1)).hom.dualMap) φ = 0 := hφ
    rwa [LinearMap.dualMap_apply'] at h0
  have hφV : (smoothCochainCoboundary (d := d) (n + 1)).app (.op V) φV = 0 := by
    have hcomm0 := congrArg ModuleCat.Hom.hom
      ((smoothOpenChainComplexFunctor (d := d)).map (homOfLE hVU) |>.comm (n + 2) (n + 1))
    simp only [ModuleCat.hom_comp] at hcomm0
    have hφVeq : φV = φ.comp ((smoothOpenChainComplexFunctor (d := d)).map
        (homOfLE hVU) |>.f (n + 1)).hom := LinearMap.dualMap_apply' _ _
    have hcomp0 : φV.comp ((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 2) (n + 1)).hom = 0 := by
      rw [hφVeq, LinearMap.comp_assoc, ← hcomm0, ← LinearMap.comp_assoc, hφcomp,
        LinearMap.zero_comp]
    change (((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 2) (n + 1)).hom.dualMap) φV = 0
    rw [LinearMap.dualMap_apply']
    exact hcomp0
  have hφVcomp : φV.comp ((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 2) (n + 1)).hom = 0 := by
    have h0 : (((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 2) (n + 1)).hom.dualMap) φV = 0 := hφV
    rwa [LinearMap.dualMap_apply'] at h0
  let φB : smoothOpenCochains (d := d) (Y := Fin d → ℂ) (.op B) (n + 1) :=
    φV.comp (c1.f (n + 1)).hom
  have hφB : (smoothCochainCoboundary (d := d) (Y := Fin d → ℂ) (n + 1)).app (.op B) φB = 0 := by
    have hcomm := congrArg ModuleCat.Hom.hom (c1.comm (n + 2) (n + 1))
    simp only [ModuleCat.hom_comp] at hcomm
    change (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
      (ModuleCat.of ℂ ℂ)).d (n + 2) (n + 1)).hom.dualMap φB = 0
    rw [LinearMap.dualMap_apply']
    calc φB.comp (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).d (n + 2) (n + 1)).hom
        = φV.comp ((c1.f (n + 1)).hom.comp
            (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
              (ModuleCat.of ℂ ℂ)).d (n + 2) (n + 1)).hom) := by
          rw [LinearMap.comp_assoc]
      _ = φV.comp (((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 2) (n + 1)).hom.comp
            (c1.f (n + 2)).hom) := by rw [hcomm]
      _ = (φV.comp ((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 2) (n + 1)).hom).comp
            (c1.f (n + 2)).hom := by rw [LinearMap.comp_assoc]
      _ = 0 := by rw [hφVcomp, LinearMap.zero_comp]
  obtain ⟨ψB, hψB⟩ := exists_smoothCochain_primitive_of_starConvex B c hBstar hcB n φB hφB
  refine ⟨V, hxV, homOfLE hVU, (c2.f n).hom.dualMap ψB, ?_⟩
  have hψBcomp : ψB.comp (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
      (ModuleCat.of ℂ ℂ)).d (n + 1) n).hom = φB := by
    have h0 : (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
        (ModuleCat.of ℂ ℂ)).d (n + 1) n).hom.dualMap ψB = φB := hψB
    rwa [LinearMap.dualMap_apply'] at h0
  have hcomm2 := congrArg ModuleCat.Hom.hom (c2.comm (n + 1) n)
  simp only [ModuleCat.hom_comp] at hcomm2
  change (((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 1) n).hom.dualMap)
    ((c2.f n).hom.dualMap ψB) = φV
  simp only [LinearMap.dualMap_apply']
  calc ψB.comp ((c2.f n).hom.comp
        ((smoothOpenChainComplexFunctor (d := d)).obj V |>.d (n + 1) n).hom)
      = ψB.comp ((((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).d (n + 1) n).hom.comp (c2.f (n + 1)).hom) := by rw [hcomm2]
    _ = (ψB.comp (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).d (n + 1) n).hom).comp (c2.f (n + 1)).hom := by
        rw [LinearMap.comp_assoc]
    _ = φB.comp (c2.f (n + 1)).hom := by rw [hψBcomp]
    _ = φV.comp ((c1.f (n + 1)).hom.comp (c2.f (n + 1)).hom) := by
        rw [LinearMap.comp_assoc]
    _ = φV.comp ((c2 ≫ c1).f (n + 1)).hom := by
        rw [HomologicalComplex.comp_f]
        simp only [ModuleCat.hom_comp]
    _ = φV := by rw [hcc]; simp

/-- A closed smooth zero-cochain is constant on a smaller neighborhood of any given
point. -/
lemma exists_eq_constantSmoothCochain_locally (x : Y) (U : TopologicalSpace.Opens Y)
    (hx : x ∈ U)
    (φ : smoothOpenCochains (d := d) (.op U) 0)
    (hφ : (smoothCochainCoboundary (d := d) 0).app (.op U) φ = 0) :
    ∃ (V : TopologicalSpace.Opens Y) (_hxV : x ∈ V) (i : V ⟶ U) (r : ℂ),
      constantSmoothZeroCochain (d := d) (.op V) r =
        (smoothCochainPresheaf (d := d) 0).map i.op φ := by
  obtain ⟨V, B, c, f1, f2, hxV, hVU, hBstar, hcB, hf1, hf2, h21, h12⟩ :=
    exists_chartBall_data (d := d) x U hx
  let c1 := SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f1 hf1)
    (ModuleCat.of ℂ ℂ)
  let c2 := SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f2 hf2)
    (ModuleCat.of ℂ ℂ)
  have hcc : c2 ≫ c1 = 𝟙 _ :=
    chainComplexMap_comp_chartBall x U hx V B f1 f2 hf1 hf2 h12
  set φV : smoothOpenCochains (d := d) (.op V) 0 :=
    (smoothCochainPresheaf (d := d) 0).map (homOfLE hVU).op φ with hφVdef
  have hφcomp : φ.comp ((smoothOpenChainComplexFunctor (d := d)).obj U |>.d 1 0).hom = 0 := by
    have h0 : (((smoothOpenChainComplexFunctor (d := d)).obj U |>.d 1 0).hom.dualMap) φ = 0 := hφ
    rwa [LinearMap.dualMap_apply'] at h0
  have hφV : (smoothCochainCoboundary (d := d) 0).app (.op V) φV = 0 := by
    have hcomm0 := congrArg ModuleCat.Hom.hom
      ((smoothOpenChainComplexFunctor (d := d)).map (homOfLE hVU) |>.comm 1 0)
    simp only [ModuleCat.hom_comp] at hcomm0
    have hφVeq : φV = φ.comp ((smoothOpenChainComplexFunctor (d := d)).map
        (homOfLE hVU) |>.f 0).hom := LinearMap.dualMap_apply' _ _
    have hcomp0 : φV.comp ((smoothOpenChainComplexFunctor (d := d)).obj V |>.d 1 0).hom = 0 := by
      rw [hφVeq, LinearMap.comp_assoc, ← hcomm0, ← LinearMap.comp_assoc, hφcomp,
        LinearMap.zero_comp]
    change (((smoothOpenChainComplexFunctor (d := d)).obj V |>.d 1 0).hom.dualMap) φV = 0
    rw [LinearMap.dualMap_apply']
    exact hcomp0
  have hφVcomp : φV.comp ((smoothOpenChainComplexFunctor (d := d)).obj V |>.d 1 0).hom = 0 := by
    have h0 : (((smoothOpenChainComplexFunctor (d := d)).obj V |>.d 1 0).hom.dualMap) φV = 0 := hφV
    rwa [LinearMap.dualMap_apply'] at h0
  let φB : smoothOpenCochains (d := d) (Y := Fin d → ℂ) (.op B) 0 :=
    φV.comp (c1.f 0).hom
  have hφB : (smoothCochainCoboundary (d := d) (Y := Fin d → ℂ) 0).app (.op B) φB = 0 := by
    have hcomm := congrArg ModuleCat.Hom.hom (c1.comm 1 0)
    simp only [ModuleCat.hom_comp] at hcomm
    change (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
      (ModuleCat.of ℂ ℂ)).d 1 0).hom.dualMap φB = 0
    rw [LinearMap.dualMap_apply']
    calc φB.comp (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)).d 1 0).hom
        = φV.comp ((c1.f 0).hom.comp
            (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) B : SSet).chainComplex
              (ModuleCat.of ℂ ℂ)).d 1 0).hom) := by
          rw [LinearMap.comp_assoc]
      _ = φV.comp (((smoothOpenChainComplexFunctor (d := d)).obj V |>.d 1 0).hom.comp
            (c1.f 1).hom) := by rw [hcomm]
      _ = (φV.comp ((smoothOpenChainComplexFunctor (d := d)).obj V |>.d 1 0).hom).comp
            (c1.f 1).hom := by rw [LinearMap.comp_assoc]
      _ = 0 := by rw [hφVcomp, LinearMap.zero_comp]
  obtain ⟨r, hr⟩ := exists_eq_smul_smoothOpenZeroAugmentation_of_starConvex B c hBstar hcB φB hφB
  refine ⟨V, hxV, homOfLE hVU, r, ?_⟩
  have hφVeq : φV = r • (smoothOpenZeroAugmentation (d := d) (.op V)).hom := by
    have step1 : φV = φB.comp (c2.f 0).hom := by
      calc φV = φV.comp ((c2 ≫ c1).f 0).hom := by rw [hcc]; simp
        _ = φV.comp ((c1.f 0).hom.comp (c2.f 0).hom) := by
            rw [HomologicalComplex.comp_f]
            simp only [ModuleCat.hom_comp]
        _ = φB.comp (c2.f 0).hom := by rw [LinearMap.comp_assoc]
    rw [step1, hr]
    rw [LinearMap.smul_comp, ← ModuleCat.hom_comp]
    show r • ModuleCat.Hom.hom ((SSet.chainComplexMap
        (TauCeti.smoothSingularSubcomplexMap f2 hf2) (ModuleCat.of ℂ ℂ)).f 0 ≫
      smoothOpenZeroAugmentation (d := d) (Y := Fin d → ℂ) (.op B)) =
    r • ModuleCat.Hom.hom (smoothOpenZeroAugmentation (d := d) (.op V))
    rw [smoothOpenZeroAugmentation_comp_subcomplexMap f2 hf2]
  show constantSmoothZeroCochain (d := d) (.op V) r = φV
  rw [hφVeq, constantSmoothZeroCochain_apply]

local instance (priority := 100) stalkFunctor_preservesZeroMorphisms (x : Y) :
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of Y) AddCommGrpCat.{0} x).PreservesZeroMorphisms where
  map_zero F G := by
    ext z
    obtain ⟨U, hxU, s, rfl⟩ := F.exists_germ_eq z
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change (ConcreteCategory.hom (G.germ U x hxU)) 0 = 0
    exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- If every closed smooth `(n + 1)`-cochain has a primitive near each point, then the
sheafified smooth-cochain complex is exact in degree `n + 1`. -/
lemma smoothCochainSheafComplexNat_exactAt_succ_of_locallyPrimitive (n : ℕ)
    (hlocal : ∀ (x : Y) (U : TopologicalSpace.Opens Y) (_hx : x ∈ U)
      (φ : smoothOpenCochains (d := d) (.op U) (n + 1)),
        (smoothCochainCoboundary (d := d) (n + 1)).app (.op U) φ = 0 →
        ∃ (V : TopologicalSpace.Opens Y) (_hxV : x ∈ V) (i : V ⟶ U)
          (ψ : smoothOpenCochains (d := d) (.op V) n),
          (smoothCochainCoboundary (d := d) n).app (.op V) ψ =
            (smoothCochainPresheaf (d := d) (n + 1)).map i.op φ) :
    (smoothCochainSheafComplexNat (d := d) (Y := Y)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff'
    (K := smoothCochainSheafComplexNat (d := d) (Y := Y))
    (i := n) (j := n + 1) (k := (n + 1) + 1) (by simp) (by simp)]
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  let P := smoothCochainPresheafComplex (d := d) (Y := Y)
  have hP : (P.sc' n (n + 1) ((n + 1) + 1)).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x) |>.Exact :=
    TopCat.Presheaf.stalkExact_of_locallyPrimitive (P.sc' n (n + 1) ((n + 1) + 1)) (by
      intro y U hyU φ hφ
      have hφ' : (smoothCochainCoboundary (d := d) (n + 1)).app (.op U) φ = 0 := by
        have h := hφ
        change (P.d (n + 1) ((n + 1) + 1)).app (.op U) φ = 0 at h
        rw [smoothCochainPresheafComplex_d] at h
        exact h
      obtain ⟨V, hyV, i, ψ, hψ⟩ := hlocal y U hyU φ hφ'
      refine ⟨V, hyV, i, ψ, ?_⟩
      change (P.d n (n + 1)).app (.op V) ψ = (P.X (n + 1)).map i.op φ
      rw [smoothCochainPresheafComplex_d]
      exact hψ) x
  let unit := smoothSheafificationUnit (d := d) (Y := Y)
  let stalkUnit := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).mapHomologicalComplex (ComplexShape.up ℕ)).map unit
  let η := (HomologicalComplex.shortComplexFunctor' AddCommGrpCat.{0}
    (ComplexShape.up ℕ) n (n + 1) ((n + 1) + 1)).map stalkUnit
  let : IsIso η.τ₁ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      (smoothCochainPresheaf (d := d) n)
  let : IsIso η.τ₂ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      (smoothCochainPresheaf (d := d) (n + 1))
  let : IsIso η.τ₃ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      (smoothCochainPresheaf (d := d) ((n + 1) + 1))
  let : IsIso η := ShortComplex.isIso_of_isIso η
  exact ShortComplex.exact_of_iso (asIso η) hP

/-- The augmented smooth zero-cochain short complex before sheafification. -/
noncomputable def constantsToSmoothCochainPresheafShortComplex :
    ShortComplex (TopCat.Presheaf AddCommGrpCat (TopCat.of Y)) :=
  ShortComplex.mk (constantsToSmoothCochainZero (d := d) (Y := Y))
    (smoothCochainCoboundary (d := d) 0)
    (constantsToSmoothCochainZero_comp_coboundary (d := d) (Y := Y))

/-- The augmented smooth zero-cochain short complex after sheafification. -/
noncomputable def constantsToSmoothCochainSheafShortComplex :
    ShortComplex (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) :=
  ShortComplex.mk (constantsToSmoothCochainZeroSheaf (d := d) (Y := Y))
    ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).map
      (smoothCochainCoboundary (d := d) 0))
    (by rw [constantsToSmoothCochainZeroSheaf, ← Functor.map_comp,
      constantsToSmoothCochainZero_comp_coboundary, Functor.map_zero])

/-- The sheafification unit between the augmented presheaf and sheaf short complexes. -/
noncomputable def constantsToSmoothCochainShortComplexSheafificationUnit :
    constantsToSmoothCochainPresheafShortComplex (d := d) (Y := Y) ⟶
      (constantsToSmoothCochainSheafShortComplex (d := d) (Y := Y)).map
        (TopCat.Sheaf.forget AddCommGrpCat (TopCat.of Y)) where
  τ₁ := toSheafify (Opens.grothendieckTopology (TopCat.of Y)) 𝓒ᵖ(TopCat.of Y; ℂ)
  τ₂ := toSheafify (Opens.grothendieckTopology (TopCat.of Y))
    (smoothCochainPresheaf (d := d) 0)
  τ₃ := toSheafify (Opens.grothendieckTopology (TopCat.of Y))
    (smoothCochainPresheaf (d := d) 1)
  comm₁₂ := (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of Y))
    (constantsToSmoothCochainZero (d := d) (Y := Y))).symm
  comm₂₃ := (toSheafify_naturality (Opens.grothendieckTopology (TopCat.of Y))
    (smoothCochainCoboundary (d := d) 0)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The augmented smooth zero-cochain presheaf short complex is exact at every stalk,
by the local constancy of closed smooth zero-cochains near a point. -/
lemma constantsToSmoothCochainPresheafShortComplex_map_stalk_exact (x : Y) :
    ((constantsToSmoothCochainPresheafShortComplex (d := d) (Y := Y)).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact :=
  TopCat.Presheaf.stalkExact_of_locallyPrimitive
    (constantsToSmoothCochainPresheafShortComplex (d := d) (Y := Y)) (by
      intro y U hyU φ hφ
      obtain ⟨V, hyV, i, r, hr⟩ := exists_eq_constantSmoothCochain_locally y U hyU φ hφ
      refine ⟨V, hyV, i, r, ?_⟩
      change (ConcreteCategory.hom ((constantsToSmoothCochainZero (d := d) (Y := Y)).app
        (.op V))) r =
        (ConcreteCategory.hom ((smoothCochainPresheaf (d := d) 0).map i.op)) φ
      rw [constantsToSmoothCochainZero_app_apply]
      exact hr) x

set_option backward.isDefEq.respectTransparency false in
/-- The augmented smooth zero-cochain sheaf short complex is exact. -/
lemma constantsToSmoothCochainSheafShortComplex_exact :
    (constantsToSmoothCochainSheafShortComplex (d := d) (Y := Y)).Exact := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  have hP : ((constantsToSmoothCochainPresheafShortComplex (d := d) (Y := Y)).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact :=
    constantsToSmoothCochainPresheafShortComplex_map_stalk_exact (d := d) x
  let unit := constantsToSmoothCochainShortComplexSheafificationUnit (d := d) (Y := Y)
  let η := ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).mapShortComplex).map unit
  let : IsIso η.τ₁ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      𝓒ᵖ(TopCat.of Y; ℂ)
  let : IsIso η.τ₂ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      (smoothCochainPresheaf (d := d) 0)
  let : IsIso η.τ₃ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      (smoothCochainPresheaf (d := d) 1)
  let : IsIso η := ShortComplex.isIso_of_isIso η
  exact ShortComplex.exact_of_iso (asIso η) hP

/-- Constant smooth zero-cochains are determined by their value at any point. -/
lemma constantSmoothZeroCochain_injective (U : (TopologicalSpace.Opens Y)ᵒᵖ)
    [Nonempty (smoothOpenSimplex (d := d) U 0)] :
    Function.Injective (constantSmoothZeroCochain (d := d) U) := by
  intro r s h
  obtain ⟨σ0⟩ := ‹Nonempty (smoothOpenSimplex (d := d) U 0)›
  have h1 := LinearMap.congr_fun h
    (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop : SSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ0).hom 1)
  rw [constantSmoothZeroCochain_apply, constantSmoothZeroCochain_apply] at h1
  simp only [LinearMap.smul_apply] at h1
  have haug : (smoothOpenZeroAugmentation (d := d) U).hom
      (((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop : SSet).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ0).hom 1) = 1 := by
    rw [smoothOpenZeroAugmentation_eq]
    have hc := congrArg (fun f : (ModuleCat.of ℂ ℂ) ⟶ ModuleCat.of ℂ ℂ => f.hom 1)
      (ιChainComplex_comp_smoothSimplicialZeroAugmentation
        (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop : SSet) σ0)
    exact hc
  rw [haug] at h1
  simpa using h1

/-- The inclusion of constant smooth zero-cochains is a monomorphism on every stalk. -/
lemma constantsToSmoothCochainZero_stalk_mono (x : Y) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (constantsToSmoothCochainZero (d := d) (Y := Y))) := by
  rw [AddCommGrpCat.mono_iff_injective]
  intro z z' h
  obtain ⟨U, hxU, r, rfl⟩ := 𝓒ᵖ(TopCat.of Y; ℂ).exists_germ_eq z
  obtain ⟨V, hxV, s, rfl⟩ := 𝓒ᵖ(TopCat.of Y; ℂ).exists_germ_eq z'
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
  obtain ⟨W, hxW, iWU, iWV, hW⟩ :=
    TopCat.Presheaf.germ_eq (smoothCochainPresheaf (d := d) (Y := Y) 0) x hxU hxV
      ((constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op U) r)
      ((constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op V) s) h
  let : Nonempty (smoothOpenSimplex (d := d) (.op W) 0) :=
    ⟨(TauCeti.SmoothSimplex.equiv₀ 𝓘(ℝ, Fin d → ℂ) W).symm ⟨x, hxW⟩⟩
  have hrs : r = s := by
    apply constantSmoothZeroCochain_injective (d := d) (.op W)
    have hr : constantSmoothZeroCochain (d := d) (.op W) r =
        (smoothCochainPresheaf (d := d) 0).map iWU.op
          ((constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op U) r) := by
      have hr0 := congrArg (fun k : 𝓒ᵖ(TopCat.of Y; ℂ).obj (.op U) ⟶
            (smoothCochainPresheaf (d := d) 0).obj (.op W) => k r)
          ((constantsToSmoothCochainZero (d := d) (Y := Y)).naturality iWU.op)
      simp only [ConcreteCategory.comp_apply] at hr0
      change (constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op W) r =
        (smoothCochainPresheaf (d := d) 0).map iWU.op
          ((constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op U) r) at hr0
      rw [constantsToSmoothCochainZero_app_apply] at hr0
      exact hr0
    have hs : constantSmoothZeroCochain (d := d) (.op W) s =
        (smoothCochainPresheaf (d := d) 0).map iWV.op
          ((constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op V) s) := by
      have hs0 := congrArg (fun k : 𝓒ᵖ(TopCat.of Y; ℂ).obj (.op V) ⟶
            (smoothCochainPresheaf (d := d) 0).obj (.op W) => k s)
          ((constantsToSmoothCochainZero (d := d) (Y := Y)).naturality iWV.op)
      simp only [ConcreteCategory.comp_apply] at hs0
      change (constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op W) s =
        (smoothCochainPresheaf (d := d) 0).map iWV.op
          ((constantsToSmoothCochainZero (d := d) (Y := Y)).app (.op V) s) at hs0
      rw [constantsToSmoothCochainZero_app_apply] at hs0
      exact hs0
    exact hr.trans (hW.trans hs.symm)
  subst s
  rw [← 𝓒ᵖ(TopCat.of Y; ℂ).germ_res_apply iWU x hxW,
    ← 𝓒ᵖ(TopCat.of Y; ℂ).germ_res_apply iWV x hxW]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sheafified inclusion of constant smooth zero-cochains is a monomorphism. -/
lemma constantsToSmoothCochainZeroSheaf_mono :
    Mono (constantsToSmoothCochainZeroSheaf (d := d) (Y := Y)) := by
  rw [TopCat.Presheaf.mono_iff_stalk_mono]
  intro x
  let unit := constantsToSmoothCochainShortComplexSheafificationUnit (d := d) (Y := Y)
  let S := (constantsToSmoothCochainPresheafShortComplex (d := d) (Y := Y)).map
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)
  let T := (constantsToSmoothCochainSheafShortComplex (d := d) (Y := Y)).map
    (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of Y) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)
  let η : S ⟶ T :=
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).mapShortComplex).map unit
  let : IsIso η.τ₁ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      𝓒ᵖ(TopCat.of Y; ℂ)
  let : IsIso η.τ₂ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      (smoothCochainPresheaf (d := d) 0)
  let : IsIso η.τ₃ :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0}
      (smoothCochainPresheaf (d := d) 1)
  let : IsIso η := ShortComplex.isIso_of_isIso η
  let : Mono S.f := constantsToSmoothCochainZero_stalk_mono (d := d) x
  change Mono T.f
  have h : T.f = inv η.τ₁ ≫ S.f ≫ η.τ₂ := by
    rw [← cancel_epi η.τ₁, η.comm₁₂]
    simp
  rw [h]
  infer_instance

/-- The constant-to-smooth cochain comparison is a quasi-isomorphism in degree zero. -/
lemma constantsToSmoothCochainSheafComplexNat_quasiIsoAt_zero :
    QuasiIsoAt (constantsToSmoothCochainSheafComplexNat (d := d) (Y := Y)) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
  · exact ⟨constantsToSmoothCochainSheafShortComplex_exact (d := d),
      constantsToSmoothCochainZeroSheaf_mono (d := d)⟩
  all_goals simp [constantsToSmoothCochainSheafComplexNat]

/-- The sheafified smooth singular cochain complex resolves the constant sheaf. -/
theorem constantsToSmoothCochainSheafComplexNat_quasiIso :
    QuasiIso (constantsToSmoothCochainSheafComplexNat (d := d) (Y := Y)) := by
  refine ⟨fun i => ?_⟩
  cases i with
  | zero => exact constantsToSmoothCochainSheafComplexNat_quasiIsoAt_zero (d := d)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt _ _
      (CochainComplex.exactAt_succ_single_obj (𝓒(TopCat.of Y; ℂ)) n)]
    exact smoothCochainSheafComplexNat_exactAt_succ_of_locallyPrimitive (d := d) n
      (fun x U hx φ hφ => exists_smoothCochain_primitive_locally (d := d) x U hx n φ hφ)

/-- The integer-indexed sheafified smooth singular cochain complex resolves the
constant sheaf. -/
theorem constantsToSmoothCochainSheafComplexInt_quasiIso :
    QuasiIso (constantsToSmoothCochainSheafComplexInt (d := d) (Y := Y)) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _).mpr
    constantsToSmoothCochainSheafComplexNat_quasiIso

end HodgeAtoms
