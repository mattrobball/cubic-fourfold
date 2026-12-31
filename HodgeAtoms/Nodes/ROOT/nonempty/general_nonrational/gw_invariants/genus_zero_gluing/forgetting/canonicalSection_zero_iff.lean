module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section_zero_locus
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.line_bundle_invertible
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section.api
import TauCeti.CategoryTheory.Monoidal.Closed.Unit

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Membership in the zero substack of the canonical section `s_D : O_X ⟶ O_X(D)` of an
effective Cartier divisor `D` on a Deligne–Mumford stack `X`, tested on an object `x` over a
scheme `T`, is equivalent to the module pullback along `x` of the inclusion `I_D ⟶ O_X`
being zero. -/
theorem canonicalSection_zero_iff {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (D : StackEffectiveCartierDivisor X hX) (T : Scheme.{u})
    (x : X.toSchPseudofunctor.obj ⟨op T⟩) :
    letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX D
    (locallyFreeSectionZeroSubstack hX
        (StackEffectiveCartierDivisor.lineBundle hX D)
        ⟨inferInstance, inferInstance⟩
        (StackEffectiveCartierDivisor.canonicalSection hX D)).objects.prop ⟨op T⟩ x ↔
      (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism
          (projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
          hX (schemeStack_isDeligneMumford T))).map D.inclusion = 0 := by
  haveI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX D
  haveI := etaleSite_hasPullbacks X.toSchPseudofunctor
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let F : SheafOfModules.{u + 1} R := StackEffectiveCartierDivisor.lineBundle hX D
  let s : SheafOfModules.unit.{u + 1} R ⟶ F :=
    StackEffectiveCartierDivisor.canonicalSection hX D
  let hF : SheafOfModules.isFiniteLocallyFree R F := ⟨inferInstance, inferInstance⟩
  let φ := inducedEtaleRingedToposMorphism
    (projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
    hX (schemeStack_isDeligneMumford T)
  let L := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) φ
  let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
    (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
      (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
  have h_obj := locallyFreeSectionZeroSubstack_objects_prop hX F hF s T x
  obtain ⟨e, he⟩ := StackEffectiveCartierDivisor.canonicalSection_zeroLocus hX D
  have hcancel : curry (λ_ (SheafOfModules.unit R)).hom ≫
      (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit R)).hom = 𝟙 _ := by
    rw [← MonoidalClosed.unitIsoSelf_inv]
    exact (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit R)).inv_hom_id
  have h_eq : e.hom ≫ sDual = D.inclusion := by
    calc
      e.hom ≫ sDual =
          e.hom ≫ ((MonoidalClosed.pre s).app (SheafOfModules.unit R) ≫
            (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit R)).hom) := rfl
      _ = (e.hom ≫ (MonoidalClosed.pre s).app (SheafOfModules.unit R)) ≫
            (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit R)).hom := by
              rw [Category.assoc]
      _ = (D.inclusion ≫ curry (λ_ (SheafOfModules.unit R)).hom) ≫
            (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit R)).hom := by
              rw [he]
      _ = D.inclusion ≫ (curry (λ_ (SheafOfModules.unit R)).hom ≫
            (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit R)).hom) := by
              rw [Category.assoc]
      _ = D.inclusion ≫ 𝟙 _ := by rw [hcancel]
      _ = D.inclusion := by rw [Category.comp_id]
  have h_sDual_eq : sDual = e.inv ≫ D.inclusion := by
    rw [← h_eq, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have h_map_sDual : L.map sDual = L.map e.inv ≫ L.map D.inclusion := by
    rw [h_sDual_eq, L.map_comp]
  haveI : IsIso e.inv := Iso.isIso_inv e
  have h_sdual_zero : L.map sDual = 0 ↔ L.map D.inclusion = 0 := by
    rw [h_map_sDual]
    exact CategoryTheory.Preadditive.IsIso.comp_left_eq_zero (L.map e.inv) (L.map D.inclusion)
  haveI : Mono sDual := by
    have hmono : Mono (e.hom ≫ sDual) := by
      rw [h_eq]
      exact D.mono_inclusion
    exact (CategoryTheory.mono_comp_iff_of_isIso e.hom sDual).1 hmono
  have h_image : Abelian.image.ι sDual =
      CategoryTheory.inv (Abelian.factorThruImage sDual) ≫ sDual := by
    calc
      Abelian.image.ι sDual = 𝟙 _ ≫ Abelian.image.ι sDual := by rw [Category.id_comp]
      _ = (CategoryTheory.inv (Abelian.factorThruImage sDual) ≫
            Abelian.factorThruImage sDual) ≫ Abelian.image.ι sDual := by
              rw [IsIso.inv_hom_id]
      _ = CategoryTheory.inv (Abelian.factorThruImage sDual) ≫
            (Abelian.factorThruImage sDual ≫ Abelian.image.ι sDual) := by
              rw [Category.assoc]
      _ = CategoryTheory.inv (Abelian.factorThruImage sDual) ≫ sDual := by
              rw [Abelian.image.fac sDual]
  have h_map_image : L.map (Abelian.image.ι sDual) =
      L.map (CategoryTheory.inv (Abelian.factorThruImage sDual)) ≫ L.map sDual := by
    rw [h_image, L.map_comp]
  haveI : IsIso (Abelian.factorThruImage sDual) := inferInstance
  haveI : IsIso (CategoryTheory.inv (Abelian.factorThruImage sDual)) := inferInstance
  have h_image_zero : L.map (Abelian.image.ι sDual) = 0 ↔ L.map sDual = 0 := by
    rw [h_map_image]
    exact CategoryTheory.Preadditive.IsIso.comp_left_eq_zero
      (L.map (CategoryTheory.inv (Abelian.factorThruImage sDual))) (L.map sDual)
  exact h_obj.trans (h_image_zero.trans h_sdual_zero)

end HodgeAtoms.Stack
