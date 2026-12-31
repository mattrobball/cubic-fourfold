module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_unit_rank
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionBundle
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Topology.Sheaves.Flasque

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)


























/-- Given a test-scheme point `v` of `V` over `x : T ⟶ X`, the dual quotient
`D_x ⟶ 𝒪_T^∨` corresponding to the graph line `1 ↦ (e_v, 1)` in `E_x ⊕ 𝒪_T`. -/
def projectiveCompletionGraphQuot
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
    (Scheme.Modules.pullback (𝟙 v.base)).obj
        (dualQuasicoherent (projectiveBundleTestModule hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE))
          (projectiveBundlePoint x))).obj ⟶
      ((InvertibleSheaf.toFiniteLocallyFree v.base).obj (InvertibleSheaf.trivial v.base)).dual.obj := by
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let sBig := (E.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (bundle.universal.1 (op v))
  let sTop : Γ((E.pullback x).obj, ⊤) :=
    ((Scheme.Modules.pullbackId v.base).hom.app (E.pullback x).obj).val.app (op ⊤) sBig
  let O_T : FiniteLocallyFreeSheaf x.base :=
    (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let eHom : O_T ⟶ E.pullback x :=
    ObjectProperty.homMk
      ((InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)
  let graphIncl : O_T ⟶ E.pullback x ⊞ O_T := biprod.lift eHom (𝟙 O_T)
  let dualMap : ((projectiveCompletionBundle X E).pullback x).dual.obj ⟶ O_T.dual.obj :=
    (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom
  let testToF₀ := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX
    (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x
  exact (Scheme.Modules.pullbackId v.base).hom.app _ ≫
    (FiniteLocallyFreeSheaf.dualFunctor.map testToF₀.inv.op).hom ≫
    dualMap

theorem projectiveCompletionGraphQuot_epi
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    Epi (projectiveCompletionGraphQuot X hX E hE bundle v) := by
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let O_T : FiniteLocallyFreeSheaf x.base :=
    (InvertibleSheaf.toFiniteLocallyFree x.base).obj (InvertibleSheaf.trivial x.base)
  let graphIncl : O_T ⟶ E.pullback x ⊞ O_T := by
    let sBig := (E.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (bundle.universal.1 (op v))
    let sTop : Γ((E.pullback x).obj, ⊤) :=
      ((Scheme.Modules.pullbackId v.base).hom.app (E.pullback x).obj).val.app (op ⊤) sBig
    let eHom : O_T ⟶ E.pullback x :=
      ObjectProperty.homMk
        ((InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)
    exact biprod.lift eHom (𝟙 O_T)
  let sec :=
    FiniteLocallyFreeSheaf.dualFunctor.map
      (biprod.snd : E.pullback x ⊞ O_T ⟶ O_T).op
  have hgi : graphIncl ≫ (biprod.snd : E.pullback x ⊞ O_T ⟶ O_T) = 𝟙 O_T := by
    change (biprod.lift _ (𝟙 O_T)) ≫ biprod.snd = 𝟙 O_T
    simp
  have hsectionFLS : sec ≫ FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op = 𝟙 _ := by
    rw [← Functor.map_comp]
    rw [← op_comp, hgi]
    simp
  have hsection : sec.hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom = 𝟙 _ := by
    simpa using congrArg (fun f => f.hom) hsectionFLS
  haveI : IsSplitEpi ((FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom) :=
    IsSplitEpi.mk' ⟨sec.hom, hsection⟩
  let D0 := projectiveBundleTestModule hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x)
  let D := dualQuasicoherent D0
  let testToF₀ := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX
    (projectiveCompletionBundle X E) (stackFiniteLocallyFree_biprod_unit_rank E hE) x
  let q1 := (Scheme.Modules.pullbackId v.base).hom.app D.obj
  let q2 := (FiniteLocallyFreeSheaf.dualFunctor.map testToF₀.inv.op).hom
  let q3 := (FiniteLocallyFreeSheaf.dualFunctor.map graphIncl.op).hom
  let q1Sec := (Scheme.Modules.pullbackId v.base).inv.app D.obj
  have hq1 : q1Sec ≫ q1 = 𝟙 _ := by
    simpa [q1, q1Sec] using Iso.inv_hom_id_app (Scheme.Modules.pullbackId v.base) D.obj
  let q1Split : SplitEpi q1 := ⟨q1Sec, hq1⟩
  have hq1epi : Epi q1 := q1Split.epi
  have hq2epi : Epi q2 := by
    letI : IsIso q2 := by dsimp [q2]; infer_instance
    infer_instance
  let q3Split : SplitEpi q3 := ⟨sec.hom, hsection⟩
  have hq3epi : Epi q3 := q3Split.epi
  have hq12 : Epi (q1 ≫ q2) := epi_comp' (f := q1) (g := q2) hq1epi hq2epi
  change Epi ((q1 ≫ q2) ≫ q3)
  exact epi_comp' (f := q1 ≫ q2) (g := q3) hq12 hq3epi

theorem projectiveCompletionGraphSection_proj
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
    let D := dualQuasicoherent (projectiveBundleTestModule hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))
      (projectiveBundlePoint x))
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree v.base).obj (InvertibleSheaf.trivial v.base))
    let m : Scheme.Modules.projectiveBundle (ODual.obj : v.base.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : v.base.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} v.base v.base (𝟙 v.base)
        (D.obj : v.base.Modules) (ODual.obj : v.base.Modules) D.property ODual.property
        (projectiveCompletionGraphQuot X hX E hE bundle v)
        (projectiveCompletionGraphQuot_epi X hX E hE bundle v)
    (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ v.base ODual.obj ODual.property)
        (projectiveBundleπ_trivialDual_isIso v.base) ≫ m) ≫
        (projectiveBundleTestπ hX
          (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
          (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
            (stackFiniteLocallyFree_biprod_unit_rank E hE))).app x =
      𝟙 v.base := by
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let D := dualQuasicoherent (projectiveBundleTestModule hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)) (projectiveBundlePoint x))
  let ODual := dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree v.base).obj (InvertibleSheaf.trivial v.base))
  letI : D.obj.IsQuasicoherent := D.property
  letI : ODual.obj.IsQuasicoherent := ODual.property
  let φ := projectiveCompletionGraphQuot X hX E hE bundle v
  have hProjMap_π : ∀ {T' T : Scheme.{u}} (g : T' ⟶ T) (A : T.Modules) (B : T'.Modules)
      [A.IsQuasicoherent] [B.IsQuasicoherent] (ψ : (Scheme.Modules.pullback g).obj A ⟶ B)
      [Epi ψ],
      Scheme.Modules.projectiveBundleMap g A B ψ ≫ A.projectiveBundleπ =
        B.projectiveBundleπ ≫ g := by
    intro T' T g A B _ _ ψ _
    have hChoose : ∀ {Q : (B.projectiveBundle ⟶ A.projectiveBundle) → Prop}
        (h : ∃ k, (k ≫ A.projectiveBundleπ = B.projectiveBundleπ ≫ g) ∧ Q k),
        Classical.choose h ≫ A.projectiveBundleπ = B.projectiveBundleπ ≫ g :=
      fun h => (Classical.choose_spec h).1
    unfold Scheme.Modules.projectiveBundleMap
    dsimp
    exact hChoose _
  have hπ := @hProjMap_π v.base v.base (𝟙 v.base) D.obj ODual.obj
    D.property ODual.property φ (projectiveCompletionGraphQuot_epi X hX E hE bundle v)
  change (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ v.base ODual.obj ODual.property)
      (projectiveBundleπ_trivialDual_isIso v.base) ≫
      @Scheme.Modules.projectiveBundleMap.{u} v.base v.base (𝟙 v.base)
        D.obj ODual.obj D.property ODual.property φ
        (projectiveCompletionGraphQuot_epi X hX E hE bundle v)) ≫
        @Scheme.Modules.projectiveBundleπ v.base D.obj D.property = 𝟙 v.base
  rw [Category.assoc, hπ]
  simp

/-- The graph section `T ⟶ P_T(E_x ⊕ 𝒪_T)` sending `1 ↦ (e_v, 1)` at a test point `v` of `V`. -/
def projectiveCompletionGraphSection
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r E)
    (v : bundle.total.toSchPseudofunctor.CoGrothendieck) :
    (stackProjectiveBundleSections hX
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))).obj
      (op ((Pseudofunctor.CoGrothendieck.map bundle.proj).obj v)) :=
  let x := (Pseudofunctor.CoGrothendieck.map bundle.proj).obj v
  let D := dualQuasicoherent (projectiveBundleTestModule hX
    (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE))
    (projectiveBundlePoint x))
  let ODual := dualQuasicoherent
    ((InvertibleSheaf.toFiniteLocallyFree v.base).obj (InvertibleSheaf.trivial v.base))
  let m : Scheme.Modules.projectiveBundle (ODual.obj : v.base.Modules) ⟶
      Scheme.Modules.projectiveBundle (D.obj : v.base.Modules) :=
    @Scheme.Modules.projectiveBundleMap.{u} v.base v.base (𝟙 v.base)
      (D.obj : v.base.Modules) (ODual.obj : v.base.Modules) D.property ODual.property
      (projectiveCompletionGraphQuot X hX E hE bundle v)
      (projectiveCompletionGraphQuot_epi X hX E hE bundle v)
  ⟨@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ v.base ODual.obj ODual.property)
      (projectiveBundleπ_trivialDual_isIso v.base) ≫ m,
    projectiveCompletionGraphSection_proj X hX E hE bundle v⟩






















end ProjectiveCompletionData

end HodgeAtoms.Stack
