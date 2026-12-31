module

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- For every proper scheme `X` over `ℂ` of dimension at most one and invertible ideal sheaf
`I ⊆ O_X`, let `O_X` be the unit module, let `O_X(D)` be the internal module Hom of
`I.toModules` into `O_X`, let `i` be the closed immersion defined by `I`, let `inclusion` be the
canonical map `I.toModules ⟶ O_X`, and define `first` as the curry of `(ρ_ I).hom ≫ inclusion`
and `second` as the unit map `O_X(D) ⟶ i_* i^* O_X(D)` from the pullback-pushforward adjunction.
Then `first ≫ second = 0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child3"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence.child3»
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper π]
    (hdim : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData)
    (hI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let O_D : X.Modules := (ihom I.toModules).obj OX
    let i : I.subscheme ⟶ X := I.subschemeι
    let inclusion : I.toModules ⟶ OX :=
      Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
    let first : OX ⟶ O_D :=
      MonoidalClosed.curry ((ρ_ I.toModules).hom ≫ inclusion)
    let second : O_D ⟶
        (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj O_D) :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app O_D
    first ≫ second = 0 := by
  let OX : X.Modules := Scheme.Modules.unit X
  let i : I.subscheme ⟶ X := I.subschemeι
  let inclusion : I.toModules ⟶ OX :=
    Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι
  let O_D : X.Modules := (ihom I.toModules).obj OX
  let first : OX ⟶ O_D := MonoidalClosed.curry ((ρ_ I.toModules).hom ≫ inclusion)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction i
  let η := adj.unit.app OX
  have hres : inclusion ≫ I.toPushforwardSubscheme = 0 := by
    apply Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun s => ?_
    apply (I.subschemeι_app_eq_zero_iff).mpr
    apply I.mem_sections_of_forall_affineOpens
    intro V iV
    exact s.2 V iV.le
  have hη_comp : η ≫ (Scheme.Modules.pushforward i).map
      (Scheme.Modules.pullbackObjUnitIso i).hom = I.toPushforwardSubscheme := by
    rw [I.toPushforwardSubscheme_def,
      ← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
      Adjunction.homEquiv_unit]
    rfl
  have hηzero : inclusion ≫ η = 0 := by
    rw [← cancel_mono ((Scheme.Modules.pushforward i).map
      (Scheme.Modules.pullbackObjUnitIso i).hom), zero_comp]
    erw [Category.assoc, hη_comp]
    exact hres
  let P := Scheme.Modules.pullback i
  have hmapzero : P.map inclusion ≫ P.map η = 0 := by
    simpa using congrArg P.map hηzero
  have htriangle : P.map η ≫ adj.counit.app (P.obj OX) = 𝟙 (P.obj OX) :=
    adj.left_triangle_components OX
  have hpullback_inclusion : P.map inclusion = 0 := by
    calc
      P.map inclusion = P.map inclusion ≫ 𝟙 (P.obj OX) := by simp
      _ = P.map inclusion ≫ (P.map η ≫ adj.counit.app (P.obj OX)) := by rw [htriangle]
      _ = (P.map inclusion ≫ P.map η) ≫ adj.counit.app (P.obj OX) := by
        rw [Category.assoc]
      _ = 0 := by rw [hmapzero, zero_comp]
  let c := (AlgebraicGeometry.Scheme.Modules.pullback i).ihomComparison I.toModules
  let E : TauCeti.AlgebraicGeometry.InvertibleSheaf X := ⟨I.toModules, hI⟩
  let E' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree X).obj E
  have hfirst : first = MonoidalClosed.curry ((ρ_ I.toModules).hom) ≫
      (ihom I.toModules).map inclusion := by
    exact MonoidalClosed.curry_natural_right ((ρ_ I.toModules).hom) inclusion
  have hcmpNat : P.map ((ihom I.toModules).map inclusion) ≫ c.app OX =
      c.app I.toModules ≫ (ihom (P.obj I.toModules)).map (P.map inclusion) := by
    simpa only [Functor.comp_map] using c.naturality inclusion
  have hcmpzero : P.map ((ihom I.toModules).map inclusion) ≫ c.app OX = 0 := by
    rw [hcmpNat, hpullback_inclusion]
    simp
  have hmapfirstzero : P.map first ≫ c.app OX = 0 := by
    calc
      P.map first ≫ c.app OX =
          P.map (MonoidalClosed.curry ((ρ_ I.toModules).hom)) ≫
            (P.map ((ihom I.toModules).map inclusion) ≫ c.app OX) := by
              rw [hfirst, Functor.map_comp, Category.assoc]
      _ = 0 := by rw [hcmpzero, comp_zero]
  haveI : IsIso c := by
    change IsIso ((AlgebraicGeometry.Scheme.Modules.pullback i).ihomComparison E'.obj)
    infer_instance
  haveI : IsIso (c.app OX) := NatIso.isIso_app_of_isIso c OX
  have hfirstzero : P.map first = 0 :=
    (cancel_mono (c.app OX)).mp (by simpa using hmapfirstzero)
  have hunit : first ≫ adj.unit.app O_D =
      adj.unit.app OX ≫ (Scheme.Modules.pushforward i).map (P.map first) :=
    adj.unit.naturality first
  change first ≫ adj.unit.app O_D = 0
  rw [hunit, hfirstzero]
  simp

end HodgeAtoms
