module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.total_coordinates
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_scheme_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom
import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open Pseudofunctor.CoGrothendieck (cartesianLift)
open scoped Bicategory MonObj
open HodgeAtoms.Stack HodgeAtoms.Stack.QuotientStack
namespace HodgeAtoms
universe u w
variable {S : Scheme.{u}} (G : Grp (Over S))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Every equivariant map between torsors over a base arrow comes from a unique arrow of the total category of the classifying stack. -/
theorem frameTorsorTotalArrow {x y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (b : x.base ⟶ y.base) (m : x.fiber.E ⟶ y.fiber.E)
    (h : m ≫ y.fiber.π = x.fiber.π ≫ b)
    (he : ∀ (T : Over S) (g : T ⟶ G.X) (l : T ⟶ x.fiber.E), (g • l) ≫ m = g • (l ≫ m)) :
    ∃! f : x ⟶ y, f.base = b ∧ ((torsorTotalSpace G).map f).hom = m := by
  let Y := pullbackObj b y.fiber
  let k : x.fiber.E ⟶ Y.E := pullback.lift m x.fiber.π h
  have k₁ : k ≫ pullback.fst y.fiber.π b = m := pullback.lift_fst _ _ _
  have k₂ : k ≫ Y.π = x.fiber.π := pullback.lift_snd _ _ _
  have pr : IsModHom G.X (show Y.E ⟶ y.fiber.E from pullback.fst y.fiber.π b) :=
    torsorPullbackFst_isModHom G y.fiber b
  have eq : ∀ (T : Over S) (g : T ⟶ G.X) (l : T ⟶ x.fiber.E), (g • l) ≫ k = g • (l ≫ k) := by
    intro T g l
    apply pullback.hom_ext
    · have hp := (TauCeti.isModHom_iff_map_smul (G := G.X)
        (show Y.E ⟶ y.fiber.E from pullback.fst y.fiber.π b)).mp pr T g (l ≫ k)
      dsimp only at hp
      erw [hp, Category.assoc (g • l) k, k₁, he, Category.assoc l k, k₁]
    · change ((g • l) ≫ k) ≫ Y.π = (g • (l ≫ k)) ≫ Y.π
      rw [Category.assoc, k₂, Hom.smul_def, Hom.smul_def, Category.assoc,
        x.fiber.isTorsor.actOver, lift_snd_assoc, Category.assoc, Y.isTorsor.actOver,
        lift_snd_assoc, Category.assoc, k₂]
  let v : x.fiber ⟶ Y := {
    u := k
    overT := k₂
    isIso := isIso_of_torsor_hom (G := G.X) x.fiber.π Y.π k k₂ eq
    equivariant := (TauCeti.isModHom_iff_map_smul k).mpr eq
    commutes := Over.mkIdTerminal.hom_ext _ _ }
  let f : x ⟶ y := ⟨b, v⟩
  have hf : ((torsorTotalSpace G).map f).hom = m := (torsorTotalSpace_map_hom G f).trans k₁
  exact ⟨f, ⟨rfl,hf⟩, fun a ha => torsorTotalSpace_map_injective G ha.1 (ha.2.trans hf.symm)⟩

/-- Representing torsors with total frame coordinates admit functorial arrows over the base. Their maps on total spaces are given by the target coordinate of the tautological source frame. -/
theorem frameTorsorTotalMaps {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    {A : FrameTransportSystem.{u,w} F} {D : FrameBasisAction A G.X} (R : FrameTotalTransport A D)
    (Q : ∀ x : F.CoGrothendieck, QuotientStackObj G.X (Over.mk (𝟙 S)) x.base)
    (τ : ∀ x, A.Fr (Q x).E ((F.map (Q x).π.op.toLoc).toFunctor.obj x.fiber))
    (X : ∀ x, FrameTotalCoordinates R x (Q x).π (τ x)) :
    let L : F.CoGrothendieck → (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
      fun x => ⟨x.base, Q x⟩
    ∃ m : ∀ {x y : F.CoGrothendieck}, (x ⟶ y) → (L x ⟶ L y),
      (∀ x, m (𝟙 x) = 𝟙 (L x)) ∧
      (∀ {x y z} (f : x ⟶ y) (h : y ⟶ z), m (f ≫ h) = m f ≫ m h) ∧
      ∀ {x y : F.CoGrothendieck} (f : x ⟶ y), (m f).base = f.base ∧
        ((torsorTotalSpace G).map (m f)).hom =
          (X y).point (cartesianLift x.fiber (Q x).π ≫ f) (τ x) := by
  intro L
  have ex := fun (x y : F.CoGrothendieck) (f : x ⟶ y) =>
    (frameTorsorTotalArrow G (x := L x) (y := L y) f.base _
      (frameTotalMorphism (X x) (X y) f).1
      (frameTotalMapLaws (X x) (X y) (X y) f (𝟙 y)).2.2).exists
  choose m hm he using ex
  refine ⟨fun {x y} => m x y, ?_, ?_, fun {x y} f => ⟨hm x y f, he x y f⟩⟩
  · intro x
    apply torsorTotalSpace_map_injective G (hm x x (𝟙 x))
    erw [CategoryTheory.Functor.map_id, he]
    exact (frameTotalMapLaws (X x) (X x) (X x) (𝟙 x) (𝟙 x)).1
  · intro x y z f h
    apply torsorTotalSpace_map_injective G
    · change (m x z (f ≫ h)).base = (m x y f).base ≫ (m y z h).base
      rw [hm, hm, hm]
      rfl
    · rw [Functor.map_comp, he]
      change _ = ((torsorTotalSpace G).map (m x y f)).hom ≫ ((torsorTotalSpace G).map (m y z h)).hom
      rw [he, he]
      exact (frameTotalMapLaws (X x) (X y) (X z) f h).2.1.symm

end HodgeAtoms
