module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.evaluation_aligned
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A natural section of `H`-torsors gives a natural section of the `G`-torsors to which they
map, over the comparison of their bases. -/
theorem exists_extendedSection {S : Scheme.{u}} (G H : Grp (Over S))
    {C : Type*} [Category* C]
    (RH : C ⥤ (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (RG : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (β : ∀ c, (RH.obj c).base.left ⟶ (RG.obj c).base.left) (hβ : ∀ c, IsIso (β c))
    (m : ∀ c, ((torsorTotalSpace H).obj (RH.obj c)).X ⟶ ((torsorTotalSpace G).obj (RG.obj c)).X)
    (hmβ : ∀ c, (m c).left ≫ (RG.obj c).fiber.π.left = (RH.obj c).fiber.π.left ≫ β c)
    (hmn : ∀ {c d : C} (f : c ⟶ d), ((torsorTotalSpace H).map (RH.map f)).hom ≫ m d =
      m c ≫ ((torsorTotalSpace G).map (RG.map f)).hom)
    (s : RH ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
      RH ⋙ torsorTotalSpace H ⋙ Mod.forget (D := Over S) H.X)
    (hs : s ≫ Functor.whiskerLeft RH (torsorTotalProjection H) = 𝟙 _) :
    ∃ s' : RG ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
        RG ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X,
      s' ≫ Functor.whiskerLeft RG (torsorTotalProjection G) = 𝟙 _ ∧
      ∀ c, ∃ w : (RH.obj c).base ⟶ (RG.obj c).base, IsIso w ∧ w.left = β c ∧
        w ≫ s'.app c = s.app c ≫ m c := by
  let πH (c : C) := (torsorTotalProjection H).app (RH.obj c)
  let πG (c : C) := (torsorTotalProjection G).app (RG.obj c)
  have hsc (c : C) : s.app c ≫ πH c = 𝟙 _ := NatTrans.congr_app hs c
  obtain ⟨w, hwd⟩ : ∃ w : ∀ c, (RH.obj c).base ⟶ (RG.obj c).base,
      ∀ c, w c = s.app c ≫ m c ≫ πG c := ⟨_, fun _ => rfl⟩
  have hwl (c : C) : (w c).left = β c := by
    have h₁ : (m c).left ≫ (πG c).left = (πH c).left ≫ β c := hmβ c
    have h₂ : (s.app c).left ≫ (πH c).left = 𝟙 _ := congrArg Over.Hom.left (hsc c)
    rw [hwd]
    change (s.app c).left ≫ (m c).left ≫ (πG c).left = _
    rw [h₁, ← Category.assoc, h₂]
    exact Category.id_comp _
  have hw (c : C) : IsIso (w c) := by
    have : IsIso ((Over.forget S).map (w c)) := by
      change IsIso (w c).left
      rw [hwl]
      exact hβ c
    exact isIso_of_reflects_iso (w c) (Over.forget S)
  have hn {c d : C} (f : c ⟶ d) : (s.app c ≫ m c) ≫ ((torsorTotalSpace G).map (RG.map f)).hom =
      (RH.map f).base ≫ s.app d ≫ m d := by
    have h := s.naturality f
    change (RH.map f).base ≫ s.app d = s.app c ≫ ((torsorTotalSpace H).map (RH.map f)).hom at h
    rw [Category.assoc, ← hmn f, ← Category.assoc, ← h, Category.assoc]
  have hb {c d : C} (f : c ⟶ d) : w c ≫ (RG.map f).base = (RH.map f).base ≫ w d := by
    have h : ((torsorTotalSpace G).map (RG.map f)).hom ≫ πG d = πG c ≫ (RG.map f).base :=
      (torsorTotalProjection G).naturality (RG.map f)
    rw [hwd, hwd]
    rw [Category.assoc, Category.assoc, ← h, ← Category.assoc (m c), ← Category.assoc (s.app c),
      ← Category.assoc (s.app c), hn f]
    simp only [Category.assoc]
  let s' : RG ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶
      RG ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X :=
    { app := fun c => inv (w c) ≫ s.app c ≫ m c
      naturality := by
        intro c d f
        change (RG.map f).base ≫ inv (w d) ≫ s.app d ≫ m d =
          (inv (w c) ≫ s.app c ≫ m c) ≫ ((torsorTotalSpace G).map (RG.map f)).hom
        apply (cancel_epi (w c)).mp
        rw [← Category.assoc (w c), hb f, Category.assoc (RH.map f).base,
          IsIso.hom_inv_id_assoc, ← Category.assoc (w c), IsIso.hom_inv_id_assoc, hn f] }
  refine ⟨s', ?_, fun c => ⟨w c, hw c, hwl c, IsIso.hom_inv_id_assoc _ _⟩⟩
  ext c : 2
  change (inv (w c) ≫ s.app c ≫ m c) ≫ πG c = 𝟙 _
  rw [Category.assoc, Category.assoc, ← hwd]
  exact IsIso.inv_hom_id (w c)

/-- An identification of a value of a coherent equivariant map transports along a change of
section over an isomorphism of tests. -/
theorem exists_extendedValue {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (hF : ∀ V, IsGroupoid (F.obj ⟨op V⟩))
    {Q : Mod (Over S) G.X} (f : CoherentEquivariantMaps G A Q)
    {V W : Over S} (w : V ⟶ W) [IsIso w] (s : V ⟶ Q.X) (s' : W ⟶ Q.X) (h : w ≫ s' = s)
    (v : F.obj ⟨op V⟩) (hv : Nonempty (v ≅ coherentEquivariantMap_at G A Q V s f))
    {z : F.CoGrothendieck} (i : (⟨V, v⟩ : F.CoGrothendieck) ≅ z) :
    ∃ j : (⟨W, coherentEquivariantMap_at G A Q W s' f⟩ : F.CoGrothendieck) ≅ z,
      w ≫ j.hom.base = i.hom.base := by
  obtain ⟨e⟩ := hv
  have hid : (coherentEquivariantMapsPrecomp G A (𝟙 Q)).obj f = f :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((coherentEquivariantMapsFunctor G A).map_id (op Q))) f
  obtain ⟨a⟩ := coherentEquivariantMap_at_aligned G A (𝟙 Q) f f (eqToHom hid.symm) w s s'
    ((Category.comp_id s).trans h.symm) (hF _)
  let k : (⟨V, v⟩ : F.CoGrothendieck) ⟶ ⟨W, coherentEquivariantMap_at G A Q W s' f⟩ :=
    ⟨w, (e ≪≫ a).hom⟩
  have hb : IsIso k.base := inferInstanceAs (IsIso w)
  have hf : IsIso k.fiber := inferInstanceAs (IsIso (e ≪≫ a).hom)
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    k hb hf
  refine ⟨(asIso k).symm ≪≫ i, ?_⟩
  exact congrArg Pseudofunctor.CoGrothendieck.Hom.base (IsIso.hom_inv_id_assoc k i.hom)

end HodgeAtoms.Stack
