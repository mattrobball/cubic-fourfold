module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.char_unit
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.character_coordinates
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false
variable (k : Type u) [Field k]
local notation "σ" => ULift (Fin 1)
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k σ
local notation "BT" => quotientStackOver (T).X (Over.mk (𝟙 S))
local notation "BG" => quotientSlice (T).X (Over.mk (𝟙 S))
local notation "sp" => (splitTorusOverSpecIso k σ).symm
local notation "wt" => Finsupp.single (⟨0⟩ : σ)

set_option backward.isDefEq.respectTransparency false in
/-- A unit determines a unique vertical automorphism on a trivialized
torsor by its action on the first character line. On the nth character
line the induced transition uses the nth power of that same unit. -/
theorem bigJFixed_BT_units (z : (BT).X.toSchPseudofunctor.CoGrothendieck)
    (x : z.base ⟶ S)
    (e : (ΩBT' T).obj z ≅ (trivialTorsorFunctor T).obj (Over.mk x))
    (he : ∃ h, (totalProj BG).map e.hom = eqToHom h) :
    let L := fun n : ℤ => torusCharacterLine sp (wt n)
    let acts := fun (a : z ⟶ z) (ha : a.base = 𝟙 z.base) (n : ℤ) (u : Γ(z.base, ⊤)ˣ) =>
      (bigJFixed_transition (L n) a (𝟙 _) ha).hom =
        (bigJFixed_transition (L n) (𝟙 z) (𝟙 _) rfl).hom ≫
          ((L n).pullback z).obj.globalSectionsSmul u.val
    (∀ a : z ⟶ z, ∀ ha : a.base = 𝟙 z.base, ∃ u : Γ(z.base, ⊤)ˣ,
      acts a ha 1 u ∧ ∀ n : ℤ, acts a ha n (u ^ n)) ∧
    ∀ u : Γ(z.base, ⊤)ˣ, ∃! a : z ⟶ z, ∃ ha : a.base = 𝟙 z.base, acts a ha 1 u := by
  intro L acts
  let Ω := ΩBT' T
  have : Ω.IsEquivalence := ΩBT'_isEquivalence T
  obtain ⟨hbij, hpow⟩ := bigJFixed_charUnit k (Over.mk x)
  have action (a : z ⟶ z) (ha : a.base = 𝟙 z.base) (g : Over.mk x ⟶ (T).X)
      (hg : Ω.map a = e.hom ≫ trivialTorsorRightTranslation T g ≫ e.inv) (n : ℤ) :
      acts a ha n (charUnit sp (wt n) g) := by
    dsimp only [acts]
    apply (cancel_epi ((Scheme.Modules.pullbackCongr ha).hom.app ((L n).pullback z).obj)).mp
    rw [bigJFixed_transition_hom, bigJFixed_transition_id]
    exact torusCharacterLine_trivial_rightTranslation_action sp (wt n) z x e he g a ha hg
  constructor
  · intro a ha
    obtain ⟨g, hg⟩ := BT_vertical_translation T z x e a ha
    refine ⟨charUnit sp (wt 1) g, action a ha g hg 1, fun n => ?_⟩
    rw [← hpow g n]
    exact action a ha g hg n
  intro u
  obtain ⟨g, hg⟩ := hbij.surjective u
  let a := Ω.preimage (e.hom ≫ trivialTorsorRightTranslation T g ≫ e.inv)
  have ha : a.base = 𝟙 z.base := preimage_conj_rightTranslation_base T x e he g
  have hmap : Ω.map a = e.hom ≫ trivialTorsorRightTranslation T g ≫ e.inv := Ω.map_preimage _
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · rw [← hg]
    exact action a ha g hmap 1
  · rintro b ⟨hb, hu⟩
    obtain ⟨f, hf⟩ := BT_vertical_translation T z x e b hb
    have hr : ∀ t : z.base, ((L 1).pullback z).rank t = 1 :=
      torusCharacterLine_rank (wt 1) z
    have hfg : f = g := by
      apply hbij.injective
      rw [hg]
      apply Units.ext
      exact (bigJFixed_vertical_scalar (L 1) hr b hb).unique (action b hb f hf 1) hu
    apply Ω.map_injective
    rw [hmap, ← hfg]
    exact hf

end HodgeAtoms
