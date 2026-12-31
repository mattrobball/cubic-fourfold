module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- The Deligne--Mumford and locally-finite-type hypotheses on base changes of `p` to
schemes, as required by the smooth-base cone grading theorem, follow from the cone
hypotheses: the fibre product is Deligne--Mumford since `X` is, and local finite type
over the scheme is the cone hypotheses' atlas clause. -/
theorem coneHypotheses_relativeDM {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (h : E.ConeHypotheses hX hB p r₁ r₀) :
    ∀ (T : Scheme) (t : StackInGroupoids.Hom (schemeStack T) B.X),
      IsDeligneMumford (twoFibreProductStack p.left t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p.left t,
          TauCeti.Stack.twoFiberProduct.snd.{1, 0} p.left t⟩ : StackOver T) := by
  intro T t
  have hDM : IsDeligneMumford (twoFibreProductStack p.left t) := by
    refine ⟨twoFibreProduct_isAlgebraicStack p.left t hX.1.isAlgebraicStack hB.1
      (schemeStack_isDeligneMumford T).isAlgebraicStack, ?_⟩
    obtain ⟨U, u, huE, huS⟩ := hX.1.exists_etale_atlas
    obtain ⟨V, v, hvE, hvS⟩ := (schemeStack_isDeligneMumford T).exists_etale_atlas
    obtain ⟨R, -⟩ := (hB.1.diagonal U (u.vcomp p.left)).2.2 V (v.vcomp t)
    obtain ⟨W, w, hwE, hwS⟩ := algebraicSpace_hasEtaleAtlas ⟨R.space, R.isAlgebraicSpace⟩
    obtain ⟨c, -, -, hcE, hcS⟩ :=
      twoFibreProduct_atlasComparison p.left t u v huE huS hvE hvS R
    exact ⟨W, w.vcomp c, compositionRepresentableEtale w c hwE hcE,
      compositionRepresentableSurjective w c hwE hwS hcS⟩
  refine ⟨hDM, ?_⟩
  rw [dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff]
  obtain ⟨A⟩ := hDM.isAlgebraicStack.nonempty_smoothAtlas
  refine ⟨hDM.isAlgebraicStack, A, ?_⟩
  have hEq : (⟨twoFibreProductStack p.left t,
        TauCeti.Stack.twoFiberProduct.snd.{1, 0} p.left t⟩ : StackOver T).atlasStr A =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
        (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p.left t))) := by
    let φ : yoneda.obj A.U ⟶ yoneda.obj T :=
      homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
        (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p.left t))
    have hφ : (yoneda.map (yoneda.preimage φ)).app (op A.U) (𝟙 A.U) =
        φ.app (op A.U) (𝟙 A.U) :=
      congrArg (fun ψ : yoneda.obj A.U ⟶ yoneda.obj T => ψ.app (op A.U) (𝟙 A.U))
        (yoneda.map_preimage φ)
    change φ.app (op A.U) (𝟙 A.U) = yoneda.preimage φ
    rw [← hφ]
    exact Category.id_comp (yoneda.preimage φ)
  rw [hEq]
  exact h.locallyFiniteType T t A

/-- A smooth algebraic stack of pure dimension is locally of finite type over its
base: a smooth atlas has locally finite type structure map. -/
theorem smoothAlgebraicStackOfDimension_isLocallyOfFiniteTypeStack
    {B : StackOver S} {b : ℤ} (hB : SmoothAlgebraicStackOfDimension B b) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack B := by
  rw [dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff]
  obtain ⟨A, hA⟩ := hB.2.1
  exact ⟨hB.1, A, inferInstance⟩

end HodgeAtoms.Stack
