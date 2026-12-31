module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

/-!
# Proper flat direct image preserves `D_qc`

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`properDirectImagePreservesQcoh` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers). The unbounded total direct image of a morphism of ringed topoi and the
additivity of the module direct image are general and are used as they are.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Let `f : X ⟶ S` be a morphism of Deligne–Mumford stacks with quasi-compact and
quasi-separated diagonals, proper, representable by algebraic spaces with flat and with locally
finitely presented projections, and whose base change along every `h_T ⟶ S` from the stack of a
scheme `T` is represented by a scheme. Let `φ` be the induced small étale ringed-topos morphism
and, for `Y = X, S`, `e_Y : D(O_Y) ≌ D(O_Y^{comm})` the equivalence of derived module categories
given by restriction of scalars along the structure-sheaf comparison. Then `e_S`, `e_X` are the
derived functors of these restrictions of scalars, and for every possibly unbounded `E ∈ D_qc(X)`
the object `e_S⁻¹(Rφ_*(e_X E))` lies in `D_qc(S)`. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh"]
theorem properDirectImagePreservesQcoh {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_hXqcqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_hSqcqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hscheme : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U)) :
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let Cₛ := SheafOfModules.{u + 1} (structureSheaf S.toSchPseudofunctor)
    let Cₓ := SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)
    let Bₛ := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor))
    let Bₓ := SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
    letI : HasDerivedCategory Cₛ := HasDerivedCategory.standard Cₛ
    letI : HasDerivedCategory Cₓ := HasDerivedCategory.standard Cₓ
    letI : HasDerivedCategory Bₛ := HasDerivedCategory.standard Bₛ
    letI : HasDerivedCategory Bₓ := HasDerivedCategory.standard Bₓ
    let Gₛ := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison S).hom
    let Gₓ := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom
    let hₛ := structureSheafDerivedModuleEquivalence S hS
    let hₓ := structureSheafDerivedModuleEquivalence X hX
    let hlimₛ := Classical.choose hₛ
    let hlimₓ := Classical.choose hₓ
    let hcolₛ := Classical.choose (Classical.choose_spec hₛ)
    let hcolₓ := Classical.choose (Classical.choose_spec hₓ)
    letI : Limits.PreservesFiniteLimits Gₛ := hlimₛ
    letI : Limits.PreservesFiniteColimits Gₛ := hcolₛ
    letI : Limits.PreservesFiniteLimits Gₓ := hlimₓ
    letI : Limits.PreservesFiniteColimits Gₓ := hcolₓ
    let eₛ := Classical.choose (Classical.choose_spec (Classical.choose_spec hₛ))
    let eₓ := Classical.choose (Classical.choose_spec (Classical.choose_spec hₓ))
    letI : (Sheaf.moduleDirectImage φ).Additive :=
      _root_.Child1 φ
    eₛ.functor = Gₛ.mapDerivedCategory ∧
      eₓ.functor = Gₓ.mapDerivedCategory ∧
      ∀ (E : DerivedCategory Cₓ),
        qcDerivedSubcategory X.toSchPseudofunctor E →
        qcDerivedSubcategory S.toSchPseudofunctor
          (eₛ.inverse.obj ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage φ).obj
            (eₓ.functor.obj E))) := by
  intro φ Cₛ Cₓ Bₛ Bₓ Gₛ Gₓ hₛ hₓ hlimₛ hlimₓ hcolₛ hcolₓ eₛ eₓ
  have specS := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hₛ))
  have specX := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hₓ))
  refine ⟨specS.1, specX.1, fun E hE => ?_⟩
  have hM := (specX.2 E).1 hE
  have hK := directImagePreservesQcOfSchemeCharts f hX hS _hproper _hscheme
    (fun g _ _ => schemeEtaleDirectImagePreservesQc g) (eₓ.functor.obj E) hM
  refine (specS.2 _).2 fun i => ?_
  have transport : ∀ {A B : Bₛ} (e : A ≅ B),
      SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) A →
      SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) B := by
    intro A B e hA
    obtain ⟨⟨q⟩⟩ := hA
    exact SheafOfModules.QuasicoherentData.isQuasicoherent
      (C := AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
      (J := etaleTopology S.toSchPseudofunctor)
      (R := ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) (M := B)
      { I := q.I
        X := q.X
        coversTop := q.coversTop
        presentation := fun j => (q.presentation j).ofIsIso (SheafOfModules.Hom.over e.hom (q.X j)) }
  let _ : HasDerivedCategory Bₛ := HasDerivedCategory.standard Bₛ
  exact transport
    ((HomologicalComplexUpToQuasiIso.homologyFunctor (C := Bₛ) (c := ComplexShape.up ℤ) i).mapIso
      (eₛ.counitIso.symm.app _)) (hK i)

end HodgeAtoms.Stack
