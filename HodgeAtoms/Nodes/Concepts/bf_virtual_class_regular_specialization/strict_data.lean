module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.strict_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tame_field

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order

namespace HodgeAtoms.Stack

local notation "Zp[" A ", " f ", " g "]" =>
  Stacks.Chow.pullbackZeroScheme f (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

/-- The zero scheme of a function `g` on `A`. -/
local notation "Zs[" A ", " g "]" =>
  Stacks.Divisors.zeroScheme A (Stacks.AlgebraicGeometry.Scheme.unitModule A) g

open HodgeAtoms.Chow.FirstChernCapCommute SchemeFundamentalCyclePreparation

/-- Each selected component of a strict parameter fibre supplies the two
local equations, lengths and finite branch maps for the strict sum. -/
theorem regularSpecialization_strictData {X Y A : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [IsFinite p] (i : A ⟶ Y) [AlgebraicGeometry.IsClosedImmersion i]
    (G : Y.presheaf.obj (op ⊤)) (s g : Y.functionFieldˣ)
    (ζ : Zp[A, 𝟙 A, i.appTop G].subscheme)
    (x : Y) (hx : x = i (Zp[A, 𝟙 A, i.appTop G].subschemeι ζ)) (h₂ : coheight x = 2)
    (b : A) (hb : b ∈ genericPoints A) (h₁ : coheight (i b) = 1) (hc : x ∈ closure {i b})
    (hz : b ∉ Set.range Zs[A, i.appTop G].subschemeι.base)
    (e : cycleComponent Y (i b) ⟶ A) (he : e ≫ i = cycleComponentι Y (i b))
    [IsLocallyNoetherian Zp[A, e, i.appTop G].subscheme] (c : ℤ)
    (hc' : ∀ d : Zp[A, e, i.appTop G].subscheme, e (Zp[A, e, i.appTop G].subschemeι d) =
      Zp[A, 𝟙 A, i.appTop G].subschemeι ζ → c = genericComponentLengthCycle _ d)
    (hg : IsUnit (Y.presheaf.germ ⊤ (i b) trivial G))
    (hg' : algebraMap _ Y.functionField (Y.presheaf.germ ⊤ (i b) trivial G) = g.val)
    (r : Y.presheaf.stalk (i b)) (hr : algebraMap _ Y.functionField r = s.val)
    (hk : RingHom.ker (i.stalkMap b).hom = Ideal.span {r}) :
      b ∈ genericPoints A ∧ coheight (i b) = 1 ∧
      ∃ (D : Scheme.{0}) (hD : IsLocallyNoetherian D)
        (j : D ⟶ cycleComponent Y (i b)) (_ : AlgebraicGeometry.IsClosedImmersion j)
        (d : D) (_ : d ∈ genericPoints D) (_ : coheight (j d) = 1)
        (r v : Y.presheaf.stalk (i b)) (t : (cycleComponent Y (i b)).functionFieldˣ)
        (w : (cycleComponent Y (i b)).presheaf.stalk (j d))
        (π : ∀ y : {y : X // p y = i b}, cycleComponent X y.val ⟶ cycleComponent Y (i b)),
        letI := hD
        (∀ y, IsFinite (π y)) ∧ (∀ y, IsDominant (π y)) ∧
        (∀ y, π y ≫ cycleComponentι Y (i b) = cycleComponentι X y.val ≫ p) ∧
        x = cycleComponentι Y (i b) (j d) ∧
        algebraMap _ Y.functionField r = s.val ∧ algebraMap _ Y.functionField v = g.val ∧
        t.val = cycleComponentFunctionFieldEquiv (i b) (Y.residue (i b) v) ∧
        algebraMap _ (cycleComponent Y (i b)).functionField w = t.val ∧
        RingHom.ker (i.stalkMap b).hom = Ideal.span {r} ∧
        RingHom.ker (j.stalkMap d).hom = Ideal.span {w} ∧
        c = genericComponentLengthCycle D d := by
  subst x
  obtain ⟨d, hd, cod, eq⟩ := regularSpecialization_strictPoint i (i.appTop G) ζ b hz e he h₁ h₂ hc
  obtain ⟨t, w, ht, hw, hj⟩ := regularSpecialization_strictFunction i (i b) e he G hg d
  have maps (y : {y : X // p y = i b}) :
      ∃ π : cycleComponent X y.val ⟶ cycleComponent Y (i b),
        IsDominant π ∧ π ≫ cycleComponentι Y (i b) = cycleComponentι X y.val ≫ p := by
    obtain ⟨z, hz⟩ := y
    dsimp only
    rw [← hz]
    exact regularSpecialization_componentMap p z
  choose π hdom hπ using maps
  refine ⟨hb, h₁, _, inferInstance, Zp[A, e, i.appTop G].subschemeι, inferInstance,
    d, hd, cod, r, _, t, w, π, fun y => ?_, hdom, hπ, ?_, hr, hg', ht, hw, hk, hj, hc' d eq⟩
  · have : IsFinite (π y ≫ cycleComponentι Y (i b)) := by rw [hπ]; infer_instance
    exact IsFinite.of_comp _ (cycleComponentι Y (i b))
  · rw [← he, Scheme.Hom.comp_apply, eq]

end HodgeAtoms.Stack
