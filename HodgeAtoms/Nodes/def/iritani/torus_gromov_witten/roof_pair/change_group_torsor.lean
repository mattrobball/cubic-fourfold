module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.torsor_extend_natural

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{0}}

/-- An arrow of a total category over an equality of tests lifts the map it covers. -/
theorem isHomLift_totalProj_of_left {S₀ : Scheme.{0}} (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {x y : H.CoGrothendieck} (m : x ⟶ y) {V : Scheme.{0}} (hV : x.base.left = V)
    (u : V ⟶ y.base.left) (h : m.base.left = eqToHom hV ≫ u) : (totalProj H).IsHomLift u m := by
  subst hV
  rw [eqToHom_refl, Category.id_comp] at h
  subst h
  exact CategoryTheory.Functor.IsHomLift.map m

/-- The map of tests under an arrow of a total category lifting a given map. -/
theorem left_of_isHomLift_totalProj {S₀ : Scheme.{0}} (H : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {x y : H.CoGrothendieck} (m : x ⟶ y) {V : Scheme.{0}} (u : V ⟶ y.base.left)
    (h : (totalProj H).IsHomLift u m) (hV : x.base.left = V) : m.base.left = eqToHom hV ≫ u := by
  have h' := CategoryTheory.IsHomLift.fac' (totalProj H) u m
  rw [eqToHom_refl, Category.comp_id] at h'
  exact h'

/-- The extension of a natural torsor map along a change of group lies over the composite of the
maps of bases, for functors with named tests. -/
theorem exists_extendedTorsorMap_over (G H : Grp (Over S)) (p : H.X ⟶ G.X)
    {C : Type*} [Category* C]
    (RH : C ⥤ (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (RG : C ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) (bd : C → Scheme.{0})
    (bH : ∀ c, (RH.obj c).base.left ⟶ bd c) (hbH : ∀ c, ∃ h, bH c = eqToHom h)
    (bG : ∀ c, (RG.obj c).base.left ⟶ bd c) (hbG : ∀ c, ∃ h, bG c = eqToHom h)
    (m : ∀ c, ((torsorTotalSpace H).obj (RH.obj c)).X ⟶ ((torsorTotalSpace G).obj (RG.obj c)).X)
    (hmb : ∀ c, (m c).left ≫ (RG.obj c).fiber.π.left ≫ bG c = (RH.obj c).fiber.π.left ≫ bH c)
    (hma : ∀ c, (p ⊗ₘ m c) ≫ ((torsorTotalSpace G).obj (RG.obj c)).mod.smul =
      ((torsorTotalSpace H).obj (RH.obj c)).mod.smul ≫ m c)
    (hmn : ∀ {c d : C} (f : c ⟶ d), ((torsorTotalSpace H).map (RH.map f)).hom ≫ m d =
      m c ≫ ((torsorTotalSpace G).map (RG.map f)).hom)
    (tH : (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (tG : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (ρ : RH ⟶ (Functor.const _).obj tH) (pr : ∀ c, bd c ⟶ tH.base.left)
    (hρ : ∀ c, (totalProj (quotientSlice H.X (Over.mk (𝟙 S)))).IsHomLift (pr c) (ρ.app c))
    (l : ((torsorTotalSpace H).obj tH).X ⟶ ((torsorTotalSpace G).obj tG).X)
    (b₀ : tH.base.left ⟶ tG.base.left)
    (hl : l.left ≫ tG.fiber.π.left = tH.fiber.π.left ≫ b₀)
    (hla : (p ⊗ₘ l) ≫ ((torsorTotalSpace G).obj tG).mod.smul =
      ((torsorTotalSpace H).obj tH).mod.smul ≫ l) :
    ∃ σ : RG ⟶ (Functor.const _).obj tG,
      (∀ c, m c ≫ ((torsorTotalSpace G).map (σ.app c)).hom =
        ((torsorTotalSpace H).map (ρ.app c)).hom ≫ l) ∧
      ∀ c, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (pr c ≫ b₀) (σ.app c) := by
  have iH (c) : IsIso (bH c) := by
    obtain ⟨h, e⟩ := hbH c
    rw [e]
    infer_instance
  have iG (c) : IsIso (bG c) := by
    obtain ⟨h, e⟩ := hbG c
    rw [e]
    infer_instance
  obtain ⟨σ, hσ⟩ := exists_extendedTorsorMap G H p RH RG (fun c => bH c ≫ inv (bG c))
    (fun c => inferInstance) m (fun c => by
      apply (cancel_mono (bG c)).mp
      rw [Category.assoc, hmb, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
    hma hmn tH tG ρ l b₀ hl hla
  refine ⟨σ, fun c => (hσ c).1, fun c => ?_⟩
  obtain ⟨eH, hH⟩ := hbH c
  obtain ⟨eG, hG⟩ := hbG c
  have h₁ := left_of_isHomLift_totalProj _ (ρ.app c) (pr c) (hρ c) eH
  refine isHomLift_totalProj_of_left _ (σ.app c) eG _ ?_
  apply (cancel_epi (bH c ≫ inv (bG c))).mp
  refine (hσ c).2.trans ?_
  rw [h₁, ← hH, ← hG, Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc]

/-- A map of torsors attached to a change of group on quotient stacks, pulled back to any stack of
tests: a natural map of the first torsors to a fixed torsor extends along the change of group. All
stacks and functors to torsors are variables. -/
theorem exists_changeGroup_torsorLift (G H : Grp (Over S)) (p : H.X ⟶ G.X)
    {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {R : CoherentGroupPresheafAction (yonedaGrp.obj H) P}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj G) P}
    {M QH QG : SchPseudofunctor.{0}} (u : M ⟶ QH) (δ : QH ⟶ QG) (h : M ⟶ QG) (hh : h = u ≫ δ)
    (WH : QH.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (WG : QG.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (bH : ∀ x, (WH.obj x).base.base.left ⟶ x.base) (hbH : ∀ x, ∃ h, bH x = eqToHom h)
    (bG : ∀ x, (WG.obj x).base.base.left ⟶ x.base) (hbG : ∀ x, ∃ h, bG x = eqToHom h)
    (m : ∀ x, ((torsorTotalSpace H).obj (WH.obj x).base).X ⟶
      ((torsorTotalSpace G).obj (WG.obj ((map δ).obj x)).base).X)
    (hmb : ∀ x, (m x).left ≫ (WG.obj ((map δ).obj x)).base.fiber.π.left ≫ bG ((map δ).obj x) =
      (WH.obj x).base.fiber.π.left ≫ bH x)
    (hma : ∀ x, (p ⊗ₘ m x) ≫ ((torsorTotalSpace G).obj (WG.obj ((map δ).obj x)).base).mod.smul =
      ((torsorTotalSpace H).obj (WH.obj x).base).mod.smul ≫ m x)
    (hmn : ∀ {x y : QH.CoGrothendieck} (f : x ⟶ y),
      ((torsorTotalSpace H).map (WH.map f).base).hom ≫ m y =
        m x ≫ ((torsorTotalSpace G).map (WG.map ((map δ).map f)).base).hom)
    (hmv : ∀ x (V : Over S) (s : V ⟶ ((torsorTotalSpace H).obj (WH.obj x).base).X),
      Nonempty (coherentEquivariantMap_at H R _ V s (WH.obj x).fiber ≅
        coherentEquivariantMap_at G A _ V (s ≫ m x) (WG.obj ((map δ).obj x)).fiber))
    (tH : (quotientSlice H.X (Over.mk (𝟙 S))).CoGrothendieck)
    (tG : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (ρ : (map u ⋙ WH) ⋙ CoGrothendieck.forget _ ⟶ (Functor.const _).obj tH)
    (pr : ∀ x : M.CoGrothendieck, x.base ⟶ tH.base.left)
    (hρ : ∀ x, (totalProj (quotientSlice H.X (Over.mk (𝟙 S)))).IsHomLift (pr x) (ρ.app x))
    (l : ((torsorTotalSpace H).obj tH).X ⟶ ((torsorTotalSpace G).obj tG).X)
    (b₀ : tH.base.left ⟶ tG.base.left)
    (hl : l.left ≫ tG.fiber.π.left = tH.fiber.π.left ≫ b₀)
    (hla : (p ⊗ₘ l) ≫ ((torsorTotalSpace G).obj tG).mod.smul =
      ((torsorTotalSpace H).obj tH).mod.smul ≫ l) :
    ∃ (t : ∀ x : M.CoGrothendieck, ((torsorTotalSpace H).obj ((map u ⋙ WH).obj x).base).X ⟶
          ((torsorTotalSpace G).obj ((map h ⋙ WG).obj x).base).X)
      (τ : (map h ⋙ WG) ⋙ CoGrothendieck.forget _ ⟶ (Functor.const _).obj tG),
      (∀ x, (t x).left ≫ ((map h ⋙ WG).obj x).base.fiber.π.left ≫ bG ((map h).obj x) =
        ((map u ⋙ WH).obj x).base.fiber.π.left ≫ bH ((map u).obj x)) ∧
      (∀ {x y : M.CoGrothendieck} (k : x ⟶ y),
        ((torsorTotalSpace H).map ((map u ⋙ WH).map k).base).hom ≫ t y =
          t x ≫ ((torsorTotalSpace G).map ((map h ⋙ WG).map k).base).hom) ∧
      (∀ x (V : Over S) (s : V ⟶ ((torsorTotalSpace H).obj ((map u ⋙ WH).obj x).base).X),
        Nonempty (coherentEquivariantMap_at H R _ V s ((map u ⋙ WH).obj x).fiber ≅
          coherentEquivariantMap_at G A _ V (s ≫ t x) ((map h ⋙ WG).obj x).fiber)) ∧
      (∀ x, t x ≫ ((torsorTotalSpace G).map (τ.app x)).hom =
        ((torsorTotalSpace H).map (ρ.app x)).hom ≫ l) ∧
      ∀ x, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift (pr x ≫ b₀) (τ.app x) := by
  subst hh
  have hmap {x y : M.CoGrothendieck} (k : x ⟶ y) :
      (map (u ≫ δ)).map k = (map δ).map ((map u).map k) := by
    have h' := Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq u δ) k
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h'
    exact h'
  have hn {x y : M.CoGrothendieck} (k : x ⟶ y) :
      ((torsorTotalSpace H).map ((map u ⋙ WH).map k).base).hom ≫ m ((map u).obj y) =
        m ((map u).obj x) ≫ ((torsorTotalSpace G).map ((map (u ≫ δ) ⋙ WG).map k).base).hom := by
    have h' := hmn ((map u).map k)
    rw [← hmap k] at h'
    exact h'
  obtain ⟨τ, hτ, hτl⟩ := exists_extendedTorsorMap_over G H p
    ((map u ⋙ WH) ⋙ CoGrothendieck.forget _) ((map (u ≫ δ) ⋙ WG) ⋙ CoGrothendieck.forget _)
    (fun x => x.base) (fun x => bH ((map u).obj x)) (fun x => hbH _)
    (fun x => bG ((map (u ≫ δ)).obj x)) (fun x => hbG _) (fun x => m ((map u).obj x))
    (fun x => hmb ((map u).obj x)) (fun x => hma ((map u).obj x)) hn tH tG ρ pr hρ l b₀ hl hla
  exact ⟨fun x => m ((map u).obj x), τ, fun x => hmb ((map u).obj x), hn,
    fun x => hmv ((map u).obj x), hτ, hτl⟩

end HodgeAtoms
