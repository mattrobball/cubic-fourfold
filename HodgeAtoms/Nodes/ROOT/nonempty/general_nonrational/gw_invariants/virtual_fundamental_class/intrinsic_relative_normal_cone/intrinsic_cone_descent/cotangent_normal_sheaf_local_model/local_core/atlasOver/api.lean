module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasSectionTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasEquivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalScalarZero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitsNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false

/-- Underlying torsor over the base, functorially in the object of the total category. -/
def quotientSliceCarrierFunctor {U : Scheme.{0}} {L C : Over U} [GrpObj L] [ModObj L C]
    {I : Type 1} [Category.{0} I]
    (Q : I ⥤ (quotientSlice L C).CoGrothendieck) : I ⥤ Over U :=
  {
    obj := fun x => (Q.obj x).fiber.E
    map := fun f => normalQuotientCarrierMap (Q.map f)
    map_id := by
      intro x
      rw [Q.map_id]
      exact congrArg (fun f => f.u) ((QuotientStack.pullbackIdIso (G := L) (P := C)
        (Q.obj x).base).app (Q.obj x).fiber).inv_hom_id
    map_comp := by
      intro x y z f g
      rw [Q.map_comp, normalQuotientCarrierMap_comp] }

theorem quotientSlice_equivariantAtlas {U B : Scheme.{0}} (ground : U ⟶ B)
    {L C : Over U} [GrpObj L] [ModObj L C] [Smooth L.hom]
    {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    (Q : Z.toSchPseudofunctor.CoGrothendieck ⥤ (quotientSlice L C).CoGrothendieck)
    [Q.Faithful]
    (b : ∀ z, (Q.obj z).base.left = z.base)
    (A : PointedContractingA1Action (schemeStack U) (schemeStack C.left)
      (schemeStackMap C.hom) (schemeStackMap ground))
    (D : PointedContractingA1Action (schemeStack U) Z π (schemeStackMap ground))
    (u : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (Q.obj z).fiber.E ⟶ (Q.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩).fiber.E)
    (φ : (schemeStack C.left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (overX : φ ≫ π ≅ schemeStackMap C.hom)
    (hunits :
    ∃ (P : Z.toSchPseudofunctor.CoGrothendieck ⥤ Over U)
      (w : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        P.obj z ⟶ P.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩),
      quotientScalarCarrierLaws (P := P) ground D w ∧ P = quotientSliceCarrierFunctor Q ∧
        HEq w u ∧
        ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
          normalQuotientUnitsNatural Q k (normalActionScaledArrow D k s)
            (u x (k.base.appTop s)) (u y s)) :
    let F := Pseudofunctor.CoGrothendieck.map φ
    ∀ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (F.obj x)).fiber.E.left,
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.π.left ≫ eqToHom (b (F.obj x)) = 𝟙 x.base) →
    (∀ {x y} (k : x ⟶ y), σ x ≫ (normalQuotientCarrierMap (Q.map (F.map k))).left = k.base ≫ σ y) →
    (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩),
      ∃ f : (φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
          (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x),
        σ ⟨T, (A.m T s).obj x⟩ ≫ (normalQuotientCarrierMap (Q.map
          ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map f))).left =
        σ ⟨T,x⟩ ≫ (u (F.obj ⟨T,x⟩) s).left) →
    (∃ w : ∀ a : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
        a.base ⟶ (Q.obj ((Pseudofunctor.CoGrothendieck.map D.zeroSection).obj a)).fiber.E.left,
      ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
        let z := F.obj x
        σ x ≫ (u z 0).left ≫ (normalQuotientCarrierMap (Q.map
          ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor z.base).map
            ((D.zeroIso z.base).hom.app z.fiber)))).left =
          w ((Pseudofunctor.CoGrothendieck.map π).obj z)) →
    ∃ (E : EquivariantMorphism A D) (_e : E.φ = φ),
      ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x y : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩)
        (_hy : (A.m T s).obj x = y),
        let z : Z.toSchPseudofunctor.CoGrothendieck :=
          ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩
        ∀ (es : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) =
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x))
          (et : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) =
            (φ.app ⟨op T⟩).toFunctor.obj y),
        let cell := (E.actMod T s).inv.app x
        let incl := Pseudofunctor.CoGrothendieck.ι
          Z.toSchPseudofunctor T
        let moveSrc : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) ⟶
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x) := eqToHom es
        let moveTgt : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
            (φ.app ⟨op T⟩).toFunctor.obj y := eqToHom et
        σ ⟨T,x⟩ ≫ (u z s).left ≫
          (normalQuotientCarrierMap (Q.map (incl.map (moveSrc ≫ cell ≫ moveTgt)))).left =
          σ ⟨T,y⟩ := by
  intro F σ hp hσ hl hz
  obtain ⟨P, w, hP, eq, hw, hn⟩ := hunits
  let R := quotientSliceCarrierFunctor Q
  have laws : quotientScalarCarrierLaws (P := R) ground D u := by
    subst P
    exact (eq_of_heq hw : w = u) ▸ hP
  refine scalarAtlas_sectionTransport (A := A) (B := D) (φ := φ)
    (P := R ⋙ Over.forget U) (v := fun z s => (u z s).left) (σ := σ)
    (fun k => hσ k) ?_ hl ?_ ?_ ?_ hz overX
  · intro x y f g h
    apply Q.map_injective
    exact quotientSlice_marked_scheme_ext (x := Q.obj (F.obj x)) (y := Q.obj y)
      (b _) (σ x) (hp x) (Q.map f) (Q.map g) h
  · intro x y k s
    have h := hn k s
    unfold normalQuotientUnitsNatural at h
    exact congrArg Over.Hom.left h.w
  · intro x
    exact congrArg Over.Hom.left (laws.1 x)
  · intro x s t
    exact congrArg Over.Hom.left (laws.2 x s t)

end HodgeAtoms.Stack.CotangentLocal
