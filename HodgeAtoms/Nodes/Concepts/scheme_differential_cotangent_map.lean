module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale.source_map
import Mathlib.Data.Fintype.Order
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Functoriality

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- The cotangent pullback map `f^* Ω_{Y/S} ⟶ Ω_{X/S}` for `f : X ⟶ Y` over an arbitrary
base scheme `S`, where the structure morphism of `X` is given by `g'`, with
`f ≫ g = g'`. It is the chosen map whose pullback–pushforward transpose sends the
differential of a local function on `Y` to the differential of its pullback to `X`
(see `schemeDifferentialCotangentMap_adj_d`), followed by the identification of
`Ω_{X/(f≫g)}` with `Ω_{X/g'}`. The choice is forced:
`schemeDifferentialCotangentMap_eq_of_adj_d` proves that any map with the same
transpose-on-differentials property equals this one. -/
@[blueprint "scheme_differential_cotangent_map"]
noncomputable def schemeDifferentialCotangentMap {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) {g' : X ⟶ S} (h : f ≫ g = g') :
    (Scheme.Modules.pullback f).obj (schemeDifferentialPair g).1 ⟶
      (schemeDifferentialPair g').1 :=
  Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) ≫
    eqToHom (congrArg (fun p : X ⟶ S => (schemeDifferentialPair p).1) h)

/-- The transpose of `schemeDifferentialCotangentMap f g h` sends the differential of a
local function on `Y` to the differential of its pullback to `X`. -/
@[blueprint "scheme_differential_cotangent_map_adj_d"]
theorem schemeDifferentialCotangentMap_adj_d {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) {g' : X ⟶ S} (h : f ≫ g = g') (U : Y.Opens)
    (b : Y.sheaf.obj.obj (op U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (schemeDifferentialCotangentMap f g h)).app U)
        ((schemeDifferentialPair g).2.d b) =
      (schemeDifferentialPair g').2.d (f.c.app (op U) b) := by
  subst h
  exact Classical.choose_spec (schemeDifferentialPair_etaleSourceMap_exists g f) U b

/-- Uniqueness of the cotangent pullback map: a morphism
`f^* Ω_{Y/S} ⟶ Ω_{X/S}` whose pullback–pushforward transpose sends the differential of a
local function on `Y` to the differential of its pullback to `X` equals
`schemeDifferentialCotangentMap`. This is the uniqueness asserted in the English statement;
it shows the choice in the definition is forced. -/
@[blueprint "scheme_differential_cotangent_map_eq_of_adj_d"]
theorem schemeDifferentialCotangentMap_eq_of_adj_d {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) {g' : X ⟶ S} (h : f ≫ g = g')
    {m : (Scheme.Modules.pullback f).obj (schemeDifferentialPair g).1 ⟶
      (schemeDifferentialPair g').1}
    (hm : ∀ (U : Y.Opens) (b : Y.sheaf.obj.obj (op U)),
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ m).app U)
          ((schemeDifferentialPair g).2.d b) =
        (schemeDifferentialPair g').2.d (f.c.app (op U) b)) :
    m = schemeDifferentialCotangentMap f g h := by
  subst h
  show m = Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) ≫
    eqToHom (congrArg (fun p : X ⟶ S => (schemeDifferentialPair p).1) (Eq.refl (f ≫ g)))
  change m = Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) ≫ 𝟙 _
  refine Eq.trans ?_ (CategoryTheory.Category.comp_id _).symm
  let e : (schemeDifferentialPair g).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials g :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap g)).symm
  let e' : (schemeDifferentialPair (f ≫ g)).1 ≅
      Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (f ≫ g) :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (f ≫ g))).symm
  have hcompat : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).postcomp e.inv.val =
      (schemeDifferentialPair g).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap g)
  have hcompat' : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).postcomp
      e'.inv.val = (schemeDifferentialPair (f ≫ g)).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap (f ≫ g))
  -- Transporting a map satisfying the characterizing property along `e` and `e'`
  -- gives a map of relative differentials, hence the canonical one.
  have key : ∀ {n : (Scheme.Modules.pullback f).obj (schemeDifferentialPair g).1 ⟶
        (schemeDifferentialPair (f ≫ g)).1},
      (∀ (U : Y.Opens) (b : Y.sheaf.obj.obj (op U)),
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U)
            ((schemeDifferentialPair g).2.d b) =
          (schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) b)) →
      (Scheme.Modules.pullback f).map e.inv ≫ n ≫ e'.hom =
        Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap f g (f ≫ g) (𝟙 S)
          (CategoryTheory.Category.comp_id (f ≫ g)).symm := by
    intro n hn
    refine (Stacks.AlgebraicGeometry.Scheme.Hom.isRelativeDifferentialsMap_iff_eq f g (f ≫ g) (𝟙 S)
      (CategoryTheory.Category.comp_id (f ≫ g)).symm _).mp ?_
    intro U a
    have h1 : e.inv.val.app (op U)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a) =
        (schemeDifferentialPair g).2.d a :=
      PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a
    have h3 : Scheme.Modules.Hom.app e'.hom (f ⁻¹ᵁ U)
        ((schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) a)) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a) := by
      have hc : e'.inv.val.app (op (f ⁻¹ᵁ U))
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a)) =
          (schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) a) :=
        PresheafOfModulesOfCommRing.Derivation.congr_d hcompat' (f.c.app (op U) a)
      have hcomp : e'.hom.val.app (op (f ⁻¹ᵁ U))
          (e'.inv.val.app (op (f ⁻¹ᵁ U))
            ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a))) =
          (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a) := by
        have h := congrArg
          (fun φ : Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (f ≫ g) ⟶
              Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials (f ≫ g) =>
            φ.val.app (op (f ⁻¹ᵁ U))
              ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a)))
          e'.inv_hom_id
        exact h
      exact (congrArg (Scheme.Modules.Hom.app e'.hom (f ⁻¹ᵁ U)) hc.symm).trans hcomp
    have hhomEq : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map e.inv ≫ n ≫ e'.hom) =
        e.inv ≫ ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n ≫
          (Scheme.Modules.pushforward f).map e'.hom) :=
      Eq.trans
        ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_left _ _)
        (congrArg (e.inv ≫ ·)
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_naturality_right _ _))
    have hA : (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Scheme.Modules.pullback f).map e.inv ≫ n ≫ e'.hom)).app U)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a) =
        ((Scheme.Modules.pushforward f).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U
            (e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a))) := by
      rw [hhomEq]
      rfl
    have hB : ((Scheme.Modules.pushforward f).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U
            (e.inv.val.app (op U) ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation g).d a))) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation (f ≫ g)).d (f.c.app (op U) a) :=
      (congrArg (fun x => ((Scheme.Modules.pushforward f).map e'.hom).app U
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ n).app U x)) h1).trans
        ((congrArg (((Scheme.Modules.pushforward f).map e'.hom).app U) (hn U a)).trans
          ((congrArg (· ((schemeDifferentialPair (f ≫ g)).2.d (f.c.app (op U) a)))
            (Scheme.Modules.pushforward_map_app f e'.hom U)).trans h3))
    exact hA.trans hB
  have hm' : (Scheme.Modules.pullback f).map e.inv ≫ m ≫ e'.hom =
      (Scheme.Modules.pullback f).map e.inv ≫
        Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) ≫ e'.hom := by
    rw [key hm, key (Classical.choose_spec
      (schemeDifferentialPair_etaleSourceMap_exists g f))]
  have hm'' : ((Scheme.Modules.pullback f).map e.inv ≫ m) ≫ e'.hom =
      ((Scheme.Modules.pullback f).map e.inv ≫
        Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f)) ≫ e'.hom :=
    (CategoryTheory.Category.assoc _ _ _).trans
      (hm'.trans (CategoryTheory.Category.assoc _ _ _).symm)
  have hmap : (Scheme.Modules.pullback f).map e.hom ≫ (Scheme.Modules.pullback f).map e.inv =
      𝟙 ((Scheme.Modules.pullback f).obj (schemeDifferentialPair g).1) :=
    (((Scheme.Modules.pullback f).map_comp e.hom e.inv).symm.trans
      (congrArg _ e.hom_inv_id)).trans ((Scheme.Modules.pullback f).map_id _)
  have hid' : e'.hom ≫ e'.inv = 𝟙 (schemeDifferentialPair (f ≫ g)).1 := e'.hom_inv_id
  calc m = 𝟙 _ ≫ (m ≫ 𝟙 _) :=
        ((CategoryTheory.Category.id_comp _).trans
          (CategoryTheory.Category.comp_id _)).symm
    _ = ((Scheme.Modules.pullback f).map e.hom ≫ (Scheme.Modules.pullback f).map e.inv) ≫
          (m ≫ (e'.hom ≫ e'.inv)) :=
        congrArg₂ (· ≫ ·) hmap.symm (congrArg (m ≫ ·) hid'.symm)
    _ = (Scheme.Modules.pullback f).map e.hom ≫
          ((Scheme.Modules.pullback f).map e.inv ≫ (m ≫ (e'.hom ≫ e'.inv))) :=
        CategoryTheory.Category.assoc _ _ _
    _ = (Scheme.Modules.pullback f).map e.hom ≫
          (((Scheme.Modules.pullback f).map e.inv ≫ m) ≫ (e'.hom ≫ e'.inv)) :=
        congrArg ((Scheme.Modules.pullback f).map e.hom ≫ ·)
          (CategoryTheory.Category.assoc _ _ _).symm
    _ = (Scheme.Modules.pullback f).map e.hom ≫
          ((((Scheme.Modules.pullback f).map e.inv ≫ m) ≫ e'.hom) ≫ e'.inv) :=
        congrArg ((Scheme.Modules.pullback f).map e.hom ≫ ·)
          (CategoryTheory.Category.assoc _ _ _).symm
    _ = (Scheme.Modules.pullback f).map e.hom ≫
          ((((Scheme.Modules.pullback f).map e.inv ≫
            Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f)) ≫
              e'.hom) ≫ e'.inv) := by rw [hm'']
    _ = (Scheme.Modules.pullback f).map e.hom ≫
          (((Scheme.Modules.pullback f).map e.inv ≫
            Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f)) ≫
              (e'.hom ≫ e'.inv)) :=
        congrArg ((Scheme.Modules.pullback f).map e.hom ≫ ·)
          (CategoryTheory.Category.assoc _ _ _)
    _ = (Scheme.Modules.pullback f).map e.hom ≫
          ((Scheme.Modules.pullback f).map e.inv ≫
            (Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) ≫
              (e'.hom ≫ e'.inv))) :=
        congrArg ((Scheme.Modules.pullback f).map e.hom ≫ ·)
          (CategoryTheory.Category.assoc _ _ _).symm
    _ = ((Scheme.Modules.pullback f).map e.hom ≫ (Scheme.Modules.pullback f).map e.inv) ≫
          (Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) ≫
            (e'.hom ≫ e'.inv)) :=
        (CategoryTheory.Category.assoc _ _ _).symm
    _ = Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) :=
        (congrArg₂ (· ≫ ·) hmap (congrArg (Classical.choose (schemeDifferentialPair_etaleSourceMap_exists g f) ≫ ·) hid')).trans
          ((CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _))

end HodgeAtoms
