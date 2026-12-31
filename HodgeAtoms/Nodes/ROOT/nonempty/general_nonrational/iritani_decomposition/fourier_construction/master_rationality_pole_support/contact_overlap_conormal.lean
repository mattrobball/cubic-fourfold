module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_conormal_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_curve_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_common_marking_open

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Scheme.Modules
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem contact_overlap_conormal
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over)) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
      ∀ (L : StackFiniteLocallyFreeModule Q),
        IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) L →
    let H := stackActionQuotientSlicePresentation T X₀.stack X₀.action
    let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
    ∀ y : Q.toSchPseudofunctor.CoGrothendieck,
      let v := W.obj y
      ∀ (r : v.base.base ⟶ ((torsorTotalSpace T).obj v.base).X), r ≫ v.base.fiber.π = 𝟙 _ →
      let z := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj v.base)
        v.base.base r v.fiber
      ∀ (P : PointedPrestableFamily y.base (n+1)) (f : P.total ⟶ X.over.left),
        HEq P z.obj.of.obj.curve →
        HEq f (z.obj.of.obj.map ≫ Limits.pullback.fst X.over.hom v.base.base.hom) →
        ∀ (Ω : P.total.Opens) (s : y.base ⟶ Ω.toScheme), s ≫ Ω.ι = P.marking (Fin.last n) →
      let J := (P.marking (Fin.last n)).ker.comap Ω.ι
    ∃ (d : (pullback s).obj J.sheaf ≅ (L.pullback y).obj),
    ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
    ∃ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ Ω.toScheme)
      (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s)
      (l : (pullback p).obj J.sheaf ≅ (pullback q).obj J.sheaf),
      (∀ k : ℕ, Mono ((pullback q).map (J ^ k).sheafι)) ∧
      l.hom ≫ (pullback q).map J.sheafι ≫ (pullbackObjUnitIso q).hom =
        (pullback p).map J.sheafι ≫ (pullbackObjUnitIso p).hom ∧
      ContactSectionChange X.over X₀.stack X₀.action y r w a b V t (p ≫ Ω.ι ≫ f) (q ≫ Ω.ι ≫ f) ∧
      (pullback a.base).map d.hom ≫ (contactTransIso L a).hom =
        (contactAlongMark s t ha hb l).hom ≫ (pullback b.base).map d.hom ≫ (contactTransIso L b).hom := by
  intro _a₀ _lifted hT X₀ Q L hL H W y v r hr z P f hP hf Ω s hs J
  let j := Fin.last n
  obtain ⟨α, charts⟩ := contact_curve_transition X act n β L hL y r hr P f hP hf
  obtain ⟨d, diff⟩ := contact_conormal_transition P j Ω s hs
  refine ⟨d ≪≫ α, ?_⟩
  intro w a b
  obtain ⟨R, φ, ψ, hφ, hψ, eφ, eψ, δ, gauge, da, db⟩ := charts w a b
  obtain ⟨U, t, p, q, et, ep, eq, ha, hb, l, hm, hl⟩ :=
    contact_common_marking_open P R j a.base b.base φ ψ hφ hψ eφ eψ Ω s hs
  refine ⟨U.toScheme, t, p, q, ha, hb, l, hm, hl, ?_, ?_⟩
  · obtain ⟨r₁, r₂, g, h₁, h₂, h₃, h₄, hg, π, u, hπ, hu, hact, hpr⟩ := gauge
    refine ⟨r₁, r₂, g, h₁, h₂, h₃, h₄, hg, U.ι ≫ π, U.ι ≫ u, ?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc, et, hπ]
    · rw [Category.assoc, hu, Category.assoc]
    · rw [Category.assoc, hact, ← Category.assoc p, ep, Category.assoc]
    · rw [Category.assoc, hpr, ← Category.assoc q, eq, Category.assoc]
  have h := diff w.base R a.base b.base φ ψ hφ hψ eφ eψ U t p q et ep eq ha hb l hl
  dsimp only [Iso.trans_hom]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, da,
    Category.assoc ((pullback b.base).map d.hom), db, ← Category.assoc, h,
    Category.assoc, Category.assoc]

end HodgeAtoms
