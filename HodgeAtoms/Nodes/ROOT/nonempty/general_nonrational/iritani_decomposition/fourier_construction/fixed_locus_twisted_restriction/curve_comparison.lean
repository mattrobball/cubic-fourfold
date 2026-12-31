module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_iso
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.def.stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal.models.api
import HodgeAtoms.Nodes.def.chow.bivariant_cap.cells
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}

/-- The proper nodal hypotheses apply also before either change of base. -/
theorem bigJFixed_universal_nodal (T : PrestableTheory Y n β) :
    IsProperNodalFamily (M := M(Y,n,β).X) (U := twoFibreProductStack T.p T.q) fst(T.p,T.q) := by
  let U : StackOver (Spec (.of ℂ)) := ⟨twoFibreProductStack T.p T.q,
    Pseudofunctor.StrongTrans.vcomp fst(T.p,T.q) M(Y,n,β).toBase⟩
  let r : StackOver.Hom U M(Y,n,β) := Over.homMk fst(T.p,T.q) rfl
  have hM : IsSeparatedDMFiniteType M(Y,n,β) := ⟨T.theory.hM,T.theory.hSep,T.theory.hFT⟩
  exact isProperNodalFamily_of_models hM (isTwoCartesian_identities r)
    (isRepresentableWith_fst_of_isTwoCartesian (stackTwoFibreProductCartesianCell_isTwoCartesian T.p T.q)
      T.flat) T.prestableModels

/-- Two choices of prestable base for the same piece have identical section
values under a single comparison of their map complexes. -/
theorem bigJFixed_curve_comparison (T : PrestableTheory Y n β)
    {Q D₁ D₂ : StackOver (Spec (.of ℂ))}
    (q : StackOver.Hom Q D₁) (x : StackOver.Hom Q M(Y,n,β)) (a : StackOver.Hom D₁ T.base)
    (e : Cell(Q.X,T.B; x.left.vcomp T.p,q.left.vcomp a.left))
    (q' : StackOver.Hom Q D₂) (a' : StackOver.Hom D₂ T.base)
    (e' : Cell(Q.X,T.B; x.left.vcomp T.p,q'.left.vcomp a'.left))
    (hQ : IsSeparatedDMFiniteType Q)
    (Ω : DifferentialStackModules (schemeStack Y.scheme))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω) :
    let M := M(Y,n,β).X
    let U := twoFibreProductStack T.p T.q
    let N := Q.X
    let hN := hQ.1
    let π : StackInGroupoids.Hom U M := fst(T.p,T.q)
    let g := x.left
    let F := T.theory.F
    let U₁ := twoFibreProductStack q.left (pulledCurves a.left T.q)
    let U₂ := twoFibreProductStack q'.left (pulledCurves a'.left T.q)
    let π₁ : StackInGroupoids.Hom U₁ N := fst(q.left,pulledCurves a.left T.q)
    let π₂ : StackInGroupoids.Hom U₂ N := fst(q'.left,pulledCurves a'.left T.q)
    let k₁ := pulledFamilyMap T.p T.q q.left x.left a.left e
    let k₂ := pulledFamilyMap T.p T.q q'.left x.left a'.left e'
    let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)
    ∀ (h₁ : IsDeligneMumford U₁) (h₂ : IsDeligneMumford U₂)
    (sq₁ : TwoCartesianSquareAt (Y := U₁.toSchPseudofunctor) π g k₁ π₁)
    (sq₂ : TwoCartesianSquareAt (Y := U₂.toSchPseudofunctor) π g k₂ π₂),
    let a₁ := (cartesianSquareCell sq₁).symm
    let a₂ := (cartesianSquareCell sq₂).symm
    let F₁ := k₁.vcomp F
    let F₂ := k₂.vcomp F
    ∃ i : (R*(π₁,hN,h₁)).obj ((dmStackDerivedPullback F₁ (SDM Y.scheme) h₁).obj Z) ≅
      (R*(π₂,hN,h₂)).obj ((dmStackDerivedPullback F₂ (SDM Y.scheme) h₂).obj Z),
    ∀ (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    (s₁ : StackInGroupoids.Hom N U₁)
    (c₁ : Cell(N, N; Pseudofunctor.StrongTrans.id N.toSchPseudofunctor, s₁.vcomp π₁))
    (κ₁ : Cell(N, U; s₁.vcomp k₁, g.vcomp s))
    (_hπ₁ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₁ g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s₁ π₁ g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s₁ a₁ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s₁ k₁ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₁ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm)
    (s₂ : StackInGroupoids.Hom N U₂)
    (c₂ : Cell(N, N; Pseudofunctor.StrongTrans.id N.toSchPseudofunctor, s₂.vcomp π₂))
    (κ₂ : Cell(N, U; s₂.vcomp k₂, g.vcomp s))
    (_hπ₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₂ g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s₂ π₂ g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s₂ a₂ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s₂ k₂ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₂ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm)
    {t : StackInGroupoids.Hom M (schemeStack Y.scheme)} (_η : Cell(M, schemeStack Y.scheme; s.vcomp F, t))
    {t' : StackInGroupoids.Hom N (schemeStack Y.scheme)} (_ζ : Cell(N, schemeStack Y.scheme; g.vcomp t, t'))
    (η₁ : Cell(N, schemeStack Y.scheme; s₁.vcomp F₁, t')) (η₂ : Cell(N, schemeStack Y.scheme; s₂.vcomp F₂, t')),
    mapValue hN h₁ (SDM Y.scheme) π₁ F₁ s₁ c₁ η₁ Z =
      i.hom ≫ mapValue hN h₂ (SDM Y.scheme) π₂ F₂ s₂ c₂ η₂ Z := by
  intro M U N hN π g F U₁ U₂ π₁ π₂ k₁ k₂ Z h₁ h₂ sq₁ sq₂
  have hz : IsBundleComplex Z := complexDual_isBundleComplex ⟨Ω,hΩ,⟨Iso.refl _⟩⟩
  exact bigJFixed_model_iso T.theory.hM T.theory.hU hN h₁ h₂
    (bigJFixed_universal_nodal T) F sq₁ sq₂ Z hz

end HodgeAtoms.Stack
