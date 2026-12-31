module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.direct_image_pure_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose

public section

open CategoryTheory MonoidalCategory Opposite

namespace HodgeAtoms.Stack

universe w

/-- The product of the two transported pairing morphisms, before transposition. -/
theorem tensorPairing_hprod
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (ρ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    (A B : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
    (T : Sheaf J (Type w))
    (g : T ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj A)
    (h : T ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})).obj B) :
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let pair := CartesianMonoidalCategory.lift g h
    let uA := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A
    let uB := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B
    letI : CategoryTheory.Limits.PreservesFiniteLimits ρ.geometric.L :=
      ρ.geometric.preservesFiniteLimits
    letI instGeoL : ρ.geometric.L.Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts ρ.geometric.L
    CartesianMonoidalCategory.lift
        (ρ.geometric.L.map g ≫ uA) (ρ.geometric.L.map h ≫ uB) =
      ρ.geometric.L.map pair ≫
        (Functor.Monoidal.μIso ρ.geometric.L (U.obj A) (U.obj B)).inv ≫
        (uA ⊗ₘ uB) := by
  dsimp only
  let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
  let pair := CartesianMonoidalCategory.lift g h
  let uA := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A
  let uB := CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B
  letI : CategoryTheory.Limits.PreservesFiniteLimits ρ.geometric.L :=
    ρ.geometric.preservesFiniteLimits
  letI instGeoL : ρ.geometric.L.Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts ρ.geometric.L
  calc
      CartesianMonoidalCategory.lift
          (ρ.geometric.L.map g ≫ uA) (ρ.geometric.L.map h ≫ uB) =
        CartesianMonoidalCategory.lift (ρ.geometric.L.map g) (ρ.geometric.L.map h) ≫
          (uA ⊗ₘ uB) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
                CartesianMonoidalCategory.tensorHom_fst,
                CartesianMonoidalCategory.lift_fst_assoc]
            · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd,
                CartesianMonoidalCategory.tensorHom_snd,
                CartesianMonoidalCategory.lift_snd_assoc]
      _ = ρ.geometric.L.map pair ≫
          (Functor.Monoidal.μIso ρ.geometric.L (U.obj A) (U.obj B)).inv ≫
            (uA ⊗ₘ uB) := by
            have hLift :
                CartesianMonoidalCategory.lift (ρ.geometric.L.map g) (ρ.geometric.L.map h) ≫
                    (Functor.Monoidal.μIso ρ.geometric.L (U.obj A) (U.obj B)).hom =
                  ρ.geometric.L.map pair := by
              exact @Functor.Monoidal.lift_μ _ _ _ _ _ _ ρ.geometric.L T
                (U.obj A) (U.obj B) instGeoL g h
            rw [← hLift]
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
            rfl


end HodgeAtoms.Stack
