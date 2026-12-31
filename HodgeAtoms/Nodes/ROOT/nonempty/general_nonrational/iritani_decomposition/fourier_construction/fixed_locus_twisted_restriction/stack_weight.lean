module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.connected_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_character
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

/-- A natural multiplicative scalar action over a connected finite type stack
has a single integer weight. The stalk test preserves nonreduced structure. -/
theorem bigJFixed_stack_weight {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X : StackOver B} (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    [ConnectedSpace (StackPoints X.X)]
    (s : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, Γ(x.base, ⊤)ˣ →* Γ(x.base, ⊤))
    (hs : ∀ {x y : X.X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x) (u : Γ(x.base, ⊤)ˣ),
      f.base.appTop.hom (s x u) = s y (Units.map f.base.appTop.hom.toMonoidHom u)) :
    ∃ n : ℤ, ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (u : Γ(x.base, ⊤)ˣ),
      s x u = ((u ^ n : Γ(x.base, ⊤)ˣ) : Γ(x.base, ⊤)) := by
  let F := X.X.toSchPseudofunctor
  have hloc (p : StackPoints X.X) :
      ∃ (n : ℤ) (x : F.CoGrothendieck), BigJFixedChartWeight s x n ∧
        IsOpen (Set.range (StackPoints.ofObj (X := X.X) x.fiber)) ∧
          p ∈ Set.range (StackPoints.ofObj (X := X.X) x.fiber) := by
    obtain ⟨V, y, hV, hc, ho, hp⟩ := bigJFixed_connected_chart hX p
    let x : F.CoGrothendieck := ⟨V, y⟩
    have : IsAffine x.base := hV
    have : ConnectedSpace x.base := hc
    obtain ⟨n, hn⟩ := bigJFixed_chart_weight s hs x
    exact ⟨n, x, hn, ho, hp⟩
  choose w z hw ho hp using hloc
  have heq (p : StackPoints X.X) (x : F.CoGrothendieck) (n : ℤ)
      (hx : BigJFixedChartWeight s x n) (a : x.base)
      (ha : StackPoints.ofObj (X := X.X) x.fiber a = p) : w p = n := by
    obtain ⟨b, hb⟩ := hp p
    exact bigJFixed_chart_overlap s (hw p) hx b a (hb.trans ha.symm)
  have hc : IsLocallyConstant w := by
    intro S
    refine isOpen_iff_forall_mem_open.mpr fun p h => ⟨_, ?_, ho p, hp p⟩
    rintro q ⟨a, ha⟩
    change w q ∈ S
    rw [heq q _ _ (hw p) a ha]
    exact h
  let p := Classical.arbitrary (StackPoints X.X)
  refine ⟨w p, ?_⟩
  intro x u
  apply TopCat.Presheaf.section_ext x.base.sheaf ⊤
  intro a _
  let R := x.base.presheaf.stalk a
  let f := x.base.fromSpecStalk a
  let y : F.CoGrothendieck := ⟨Spec R, (F.map f.op.toLoc).toFunctor.obj x.fiber⟩
  let g : y ⟶ x := ⟨f, 𝟙 _⟩
  have : IsAffine y.base := inferInstanceAs (IsAffine (Spec R))
  have : ConnectedSpace y.base := inferInstanceAs (ConnectedSpace (PrimeSpectrum R))
  obtain ⟨n, hn⟩ := bigJFixed_chart_weight s hs y
  let b := Classical.arbitrary y.base
  have hpn : w p = n := (hc.apply_eq_of_preconnectedSpace p _).trans (heq _ y n hn b rfl)
  have h := hs g u
  rw [hn y (𝟙 y), ← hpn, ← map_zpow] at h
  change f.appTop.hom (s x u) = f.appTop.hom (↑(u ^ w p)) at h
  dsimp only [f] at h
  rw [Scheme.fromSpecStalk_appTop] at h
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
  have hid : (Spec R).presheaf.map (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op =
      𝟙 _ := (Spec R).presheaf.map_id _
  rw [hid, Category.comp_id] at h
  exact h

end HodgeAtoms
