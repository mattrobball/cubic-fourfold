module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasOver.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasOver.api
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
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)

set_option backward.isDefEq.respectTransparency false

theorem conormalCarrier_geometricLaws
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
    (laws : quotientScalarUnitLaws ground d v) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Z := (conormalTranslationQuotient d).X
    let Q := conormalQuotientTotal d
    let u : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (Q.obj z).fiber.E ⟶ (Q.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩).fiber.E := v.unit
    ∃ (P : Z.toSchPseudofunctor.CoGrothendieck ⥤ Over U)
      (w : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        P.obj z ⟶ P.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩),
      quotientScalarCarrierLaws (P := P) ground D w ∧ P = quotientSliceCarrierFunctor Q ∧
        HEq w u ∧
        ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
          normalQuotientUnitsNatural Q k (normalActionScaledArrow D k s)
            (u x (k.base.appTop s)) (u y s) := by
  let := conormalTranslationGrpObjAdapter G
  let := conormalTranslationAction d
  let : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  exact ⟨conormalCarrierFunctor d, v.unit, laws.1, rfl, HEq.rfl, fun k s => v.naturality k s⟩

include hG in
theorem conormalAtlasUnit_lift
    (A : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (A.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
    (φ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    let F := Pseudofunctor.CoGrothendieck.map φ
    ∀ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (F.obj x)).fiber.E.left,
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.π.left ≫ eqToHom (F.obj x).fiber.2 = 𝟙 x.base) →
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.eps.left = x.fiber.down.as) →
    let u : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (Q.obj z).fiber.E ⟶ (Q.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩).fiber.E := v.unit
    (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩),
      ∃ f : (φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
          (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x),
        σ ⟨T, (A.m T s).obj x⟩ ≫ (normalQuotientCarrierMap (Q.map
          ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map f))).left =
        σ ⟨T,x⟩ ≫ (u (F.obj ⟨T,x⟩) s).left) := by
  refine fun σ hπ hε => ?_
  exact conormalAtlas_scaledLift ground d hG A hc D v φ σ hπ hε


theorem conormalAtlasUnit_zero
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
    (laws : quotientScalarUnitLaws ground d v)
    (φ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    let F := Pseudofunctor.CoGrothendieck.map φ
    ∀ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (F.obj x)).fiber.E.left,
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.π.left ≫ eqToHom (F.obj x).fiber.2 = 𝟙 x.base) →
    let u : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (Q.obj z).fiber.E ⟶ (Q.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩).fiber.E := v.unit
    (∃ w : ∀ a : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
        a.base ⟶ (Q.obj ((Pseudofunctor.CoGrothendieck.map D.zeroSection).obj a)).fiber.E.left,
      ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
        let z := F.obj x
        σ x ≫ (u z 0).left ≫ (normalQuotientCarrierMap (Q.map
          ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor z.base).map
            ((D.zeroIso z.base).hom.app z.fiber)))).left =
          w ((Pseudofunctor.CoGrothendieck.map (conormalTranslationQuotient d).toBase).obj z)) := by
  refine fun σ hπ => ?_
  exact conormalAtlas_markZero ground d D v laws φ σ hπ


include hG in
theorem conormalAtlasUnit_equivariant
    (A : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (A.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
    (laws : quotientScalarUnitLaws ground d v)
    (φ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (overX : φ ≫ (conormalTranslationQuotient d).toBase ≅ schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    let F := Pseudofunctor.CoGrothendieck.map φ
    ∀ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (F.obj x)).fiber.E.left,
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.π.left ≫ eqToHom (F.obj x).fiber.2 = 𝟙 x.base) →
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.eps.left = x.fiber.down.as) →
    (∀ {x y} (k : x ⟶ y), σ x ≫ (normalQuotientCarrierMap (Q.map (F.map k))).left = k.base ≫ σ y) →
    let u : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (Q.obj z).fiber.E ⟶ (Q.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩).fiber.E := v.unit
    ∃ (E : EquivariantMorphism A D) (_e : E.φ = φ),
      ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x y : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩)
        (_hy : (A.m T s).obj x = y),
        let z : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck :=
          ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩
        ∀ (es : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) =
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x))
          (et : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) =
            (φ.app ⟨op T⟩).toFunctor.obj y),
        let cell := (E.actMod T s).inv.app x
        let incl := Pseudofunctor.CoGrothendieck.ι
          (conormalTranslationQuotient d).X.toSchPseudofunctor T
        let moveSrc : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) ⟶
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x) := eqToHom es
        let moveTgt : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
            (φ.app ⟨op T⟩).toFunctor.obj y := eqToHom et
        σ ⟨T,x⟩ ≫ (u z s).left ≫
          (normalQuotientCarrierMap ((conormalQuotientTotal d).map (incl.map (moveSrc ≫ cell ≫ moveTgt)))).left =
          σ ⟨T,y⟩ := by
  refine fun σ hπ hε hn => ?_
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  letI Q := conormalQuotientTotal d
  letI C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
  letI L := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X
  have : Smooth L.hom := (conormalGroup_smooth G hG).1
  have : Q.IsEquivalence := sliceExtensionTotalComparison_isEquivalence (quotientSlice L C)
  letI Z := (conormalTranslationQuotient d).X
  letI π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    (conormalTranslationQuotient d).toBase
  letI b : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, (Q.obj z).base.left = z.base :=
    fun z => z.fiber.2
  letI u : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      (Q.obj z).fiber.E ⟶ (Q.obj ⟨z.base,(D.m z.base s).obj z.fiber⟩).fiber.E := v.unit
  set_option backward.isDefEq.respectTransparency true in
    with_reducible
      exact quotientSlice_equivariantAtlas ground (L := L) (C := C)
        (Z := (conormalTranslationQuotient d).X) (π := π)
        Q b A D u φ overX (conormalCarrier_geometricLaws ground d D v laws)
        σ hπ hn (conormalAtlasUnit_lift ground d hG A hc D v φ σ hπ hε)
        (conormalAtlasUnit_zero ground d D v laws φ σ hπ)

include hG in
theorem conormalAtlas_materialize
    (A : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (A.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
    (laws : quotientScalarUnitLaws ground d v)
    (φ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (overX : φ ≫ (conormalTranslationQuotient d).toBase ≅ schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    let F := Pseudofunctor.CoGrothendieck.map φ
    ∀ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (F.obj x)).fiber.E.left,
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.π.left ≫ eqToHom (F.obj x).fiber.2 = 𝟙 x.base) →
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.eps.left = x.fiber.down.as) →
    (∀ {x y} (k : x ⟶ y), σ x ≫ (normalQuotientCarrierMap (Q.map (F.map k))).left = k.base ≫ σ y) →
    ∃ (E : EquivariantMorphism A D) (e : E.φ = φ),
      ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x y : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩)
        (hy : (A.m T s).obj x = y),
        let z : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck :=
          ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩
        ∀ (es : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) =
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x))
          (et : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) =
            (φ.app ⟨op T⟩).toFunctor.obj y),
        let cell := (E.actMod T s).inv.app x
        let incl := Pseudofunctor.CoGrothendieck.ι
          (conormalTranslationQuotient d).X.toSchPseudofunctor T
        let moveSrc : (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x) ⟶
            (D.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x) := eqToHom es
        let moveTgt : (E.φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
            (φ.app ⟨op T⟩).toFunctor.obj y := eqToHom et
        σ ⟨T,x⟩ ≫ (v.unit z s).left ≫
          (normalQuotientCarrierMap ((conormalQuotientTotal d).map (incl.map (moveSrc ≫ cell ≫ moveTgt)))).left =
          σ ⟨T,y⟩ := by
  refine fun σ hπ hε hn => ?_
  exact conormalAtlasUnit_equivariant ground d hG A hc D v laws φ overX σ hπ hε hn

end HodgeAtoms.Stack.CotangentLocal
