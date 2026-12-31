module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_cotangent_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_cotangent_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_conormal_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_naturality
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
open Scheme.Modules
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Lift a normal eigensummand through an endpoint fibre, retaining its
prescribed restriction and an invariant splitting of the fixed quotient. -/
theorem seidelEndProjectedLifts (F W E : SmoothProjectiveComplexVariety)
    (s : F.over ⟶ W.over) (j : W.over ⟶ E.over)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion (s ≫ j).left]
    (hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s.left)
    {P : Scheme.{0}} (π : E.scheme ⟶ P) (z : S ⟶ P) [IsClosedImmersion z]
    (sq : IsPullback j.left W.structureMap π z)
    (u : E.over ⟶ E.over) (v : W.over ⟶ W.over) (a : P ⟶ P)
    (ha : u.left ≫ π = π ≫ a)
    (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z)
    (x : Γ(S, ⊤)) (he : conormalSquareMap ca = conormalSquareMap cb ≫
      globalSectionsSmul z.conormal.obj x)
    (caE : (s ≫ j).left ≫ u.left = 𝟙 _ ≫ (s ≫ j).left)
    (caW : s.left ≫ v.left = 𝟙 _ ≫ s.left)
    (caJ : j.left ≫ u.left = v.left ≫ j.left) :
    let y := F.structureMap.appTop x
    let B : s.left.conormal.obj ⟶ s.left.conormal.obj :=
      (pullbackId F.scheme).inv.app s.left.conormal.obj ≫ conormalSquareMap caW
    IsUnit (y - 1) → IsIso (B - 𝟙 _) →
    let i := s ≫ j
    letI : F.scheme.Over S := ⟨F.structureMap⟩
    letI : E.scheme.Over S := ⟨E.structureMap⟩
    letI : i.left.IsOver S := ⟨i.w⟩
    letI : u.left.IsOver S := ⟨u.w⟩
    let Ω := E.scheme.relativeDifferentials ℂ
    letI : W.scheme.Over S := ⟨W.structureMap⟩
    letI : s.left.IsOver S := ⟨s.w⟩
    letI : j.left.IsOver S := ⟨j.w⟩
    letI : v.left.IsOver S := ⟨v.w⟩
    let d := pointedCotangentMap i.left i.left u.left (caE.trans (Category.id_comp _))
    let D := pointedCotangentMap s.left s.left v.left (caW.trans (Category.id_comp _))
    let R := pointedCotangentMap s.left i.left j.left rfl
    let zW := conormalToPullbackDifferentialsMap F.scheme W.scheme W.structureMap s.left
    ∀ (K : F.scheme.Modules) (r : Γ(F.scheme, ⊤)), IsUnit (r - y) →
      ∀ l : K ⟶ s.left.conormal.obj, l ≫ zW ≫ D = globalSectionsSmul K r ≫ l ≫ zW →
      (∃ b : F.scheme.relativeDifferentials ℂ ⟶ (pullback i.left).obj Ω,
        b ≫ R ≫ cotangentMap ℂ s.left = 𝟙 _ ∧ b ≫ d = b) ∧
      ∃ m : K ⟶ (pullback i.left).obj Ω, m ≫ R = l ≫ zW ∧
        m ≫ d = globalSectionsSmul K r ≫ m := by
  intro y B hy hB i
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : E.scheme.Over S := ⟨E.structureMap⟩
  let : W.scheme.Over S := ⟨W.structureMap⟩
  let : i.left.IsOver S := ⟨i.w⟩
  let : u.left.IsOver S := ⟨u.w⟩
  let : v.left.IsOver S := ⟨v.w⟩
  let : s.left.IsOver S := ⟨s.w⟩
  let : j.left.IsOver S := ⟨j.w⟩
  intro Ω d D R zW K r hr l hl
  have : Smooth W.structureMap := W.smooth
  have : Smooth F.structureMap := F.smooth
  have : IsProjective W.structureMap := W.projective
  have : IsProjective F.structureMap := F.projective
  obtain ⟨_, hseq, _⟩ := conormalSequence_fixedQuotient F.scheme W.scheme W.structureMap
    F.structureMap s.left s.w
  have : Mono zW := hseq.mono_f
  have hz : zW ≫ D = B ≫ zW := by
    unfold D B
    rw [pointedCotangentMap_eq, Category.assoc]
    exact bigJFixed_conormal_naturality W F s v caW
  have heig : l ≫ B = globalSectionsSmul K r ≫ l := by
    rw [← cancel_mono zW, Category.assoc, ← hz, hl, Category.assoc]
  obtain ⟨⟨b, hb, hb'⟩, _, lift⟩ := seidelEndCotangentArrows F W E s j hs π z sq u v a ha
    ca cb x he caE caW caJ hy hB
  obtain ⟨m, hm, hm'⟩ := lift K r hr l heig
  let g := conormalToPullbackDifferentialsMap F.scheme E.scheme E.structureMap i.left
  refine ⟨⟨b, ?_, ?_⟩, m ≫ g, ?_, ?_⟩
  · have hq : R ≫ cotangentMap ℂ s.left = cotangentMap ℂ (s.left ≫ j.left) := by
      unfold R
      rw [pointedCotangentMap_eq, cotangentMap_comp]
      simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
        Category.id_comp, Category.assoc]
    rw [hq]
    exact hb
  · unfold d
    rw [pointedCotangentMap_eq]
    exact hb'
  · let β := (pullbackId F.scheme).inv.app (s.left ≫ j.left).conormal.obj ≫
      conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.scheme) (q := j.left)
        (Category.id_comp (s.left ≫ j.left)).symm
    have hg : g ≫ R = β ≫ zW := by
      unfold R β
      rw [pointedCotangentMap_eq, Category.assoc]
      exact seidelConormalRestriction E W F i s j (Category.id_comp _).symm
    have hlift : m ≫ β = l := hm
    rw [Category.assoc, hg, ← Category.assoc, hlift]
  · unfold d
    rw [pointedCotangentMap_eq, Category.assoc]
    exact hm'

end HodgeAtoms
