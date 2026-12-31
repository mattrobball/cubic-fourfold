module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.ClassRule
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.ZeroScheme
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinComponentDischarge
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisorUnit
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.stacks_section
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.section_rule.api
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import StacksFrontier.AlgebraicGeometry.Chow.ChernCapRuleIndependence
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionIndependence
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisor
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.GysinFirstChernCap

/-! # The first Chern class cap and the cap of the Stacks project -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms.Chow

open StacksHomotopyBridge

universe u

/-- The cap product with the first Chern class of an invertible module, defined with rational
trivializations, is the one of the Stacks project. -/
theorem tauCeti_chowEquiv_cyclesChernCap_ofInvertible (k : Type u) [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (L : X.Modules) [SheafOfModules.isInvertible X L]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    {n : ℤ} (α : cyclesOfDimension X (n + 1)) :
    tauCeti_chowEquiv (X ↘ Spec (.of k)) n (cyclesChernCap k L α) =
      Stacks.Chow.firstChernClassCapOfInvertible (Stacks.Chow.fieldChowSituation k)
        (X ↘ Spec (.of k)) n L
        (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + 1)) α) := by
  refine (tauCeti_chowEquiv_cyclesChernCap k L α).trans ?_
  refine Stacks.Chow.firstChernClassCap_congr (Stacks.Chow.fieldChowSituation k)
    (X ↘ Spec (.of k)) n _ _ (fun W hW hDim => ?_) _
  have : IsLocallyNoetherian W.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (W.subschemeι ≫ X ↘ Spec (.of k))
  let M := (Scheme.Modules.pullback W.subschemeι).obj L
  let t := (TauCeti.SheafOfModules.exists_dense_open_trivialization M).choose_spec
  obtain ⟨s, hs, hsx⟩ := exists_isCoordinateAt_rationalSectionDivisor M t.2.2.some t.2.1
  have hM : ∀ x : W.subscheme, Stacks.Divisors.IsTrivializedNear M x := fun x => by
    obtain ⟨V, t', hx⟩ := AlgebraicGeometry.Scheme.Modules.exists_mem_trivialization M x
    exact ⟨V, hx, _, fun y hy => isStalkBasis_germ_trivializationGenerator M t' y hy⟩
  have hcyc : sectionDivisorRule k L n W hW hDim =
      Stacks.Chow.chernComponentCycle (Stacks.Chow.fieldChowSituation k)
        (W.subschemeι ≫ X ↘ Spec (.of k)) hDim hM s := by
    refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    obtain ⟨b, hb, hbx⟩ := hsx x
    refine Eq.trans ?_ (hbx.trans (Stacks.Chow.chernComponentCycle_apply_of_isCoordinateAt
      (Stacks.Chow.fieldChowSituation k) (W.subschemeι ≫ X ↘ Spec (.of k)) hDim hM s hb).symm)
    exact congrArg (fun c : AlgebraicCycle W.subscheme ℤ => c x)
      (sectionDivisorRule_apply k L n W hW hDim)
  refine QuotientAddGroup.eq_iff_sub_mem.1 ?_
  rw [hcyc]
  exact (Stacks.Chow.mk_chernComponentCycleRule_eq (Stacks.Chow.fieldChowSituation k)
    (X ↘ Spec (.of k)) n L W _ hDim hs).symm

/-- Gysin pullback to the zero scheme of a function commutes with the first Chern class of an
invertible module, in terms of cycles over a field. -/
theorem gysinChowOfInvertible_cyclesChernCap (k : Type u) [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) [hp : LocallyOfFiniteType p]
    (g : Γ(Stacks.AlgebraicGeometry.Scheme.unitModule X, ⊤)) (N : X.Modules)
    [SheafOfModules.isInvertible X N]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    (a : ℤ) (β : cyclesOfDimension X (a + 1 + 1)) :
    let I := Stacks.Divisors.zeroScheme X (Stacks.AlgebraicGeometry.Scheme.unitModule X) g
    letI : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ p)
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    letI : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ p⟩
    letI : LocallyOfFiniteType (X ↘ Spec (.of k)) := hp
    letI : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ p))
    ∀ (γ : cyclesOfDimension I.subscheme (a + 1))
      (_ : tauCeti_chowEquiv (I.subschemeι ≫ p) (a + 1) (cycleClass γ) =
        Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation k) p (a + 1)
          (Stacks.AlgebraicGeometry.Scheme.unitModule X) g (tauCeti_chowEquiv p (a + 1 + 1) (cycleClass β))),
      tauCeti_chowEquiv (I.subschemeι ≫ p) a
          (cyclesChernCap k ((Scheme.Modules.pullback I.subschemeι).obj N) γ) =
        Stacks.Chow.gysinChowOfInvertible (Stacks.Chow.fieldChowSituation k) p a
          (Stacks.AlgebraicGeometry.Scheme.unitModule X) g
          (tauCeti_chowEquiv p (a + 1) (cyclesChernCap k N β)) := by
  intro I
  let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ p)
  let : X.Over (Spec (.of k)) := ⟨p⟩
  let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ p⟩
  let : LocallyOfFiniteType (X ↘ Spec (.of k)) := hp
  let : LocallyOfFiniteType (I.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (I.subschemeι ≫ p))
  intro γ hγ
  have h1 := tauCeti_chowEquiv_cyclesChernCap_ofInvertible k N β
  have h2 := tauCeti_chowEquiv_cyclesChernCap_ofInvertible k
    ((Scheme.Modules.pullback I.subschemeι).obj N) γ
  rw [tauCeti_chowEquiv_mk, tauCeti_chowEquiv_mk] at hγ
  rw [← Stacks.Chow.firstChernClassCapChow_mk] at h1 h2
  refine h2.trans (Eq.trans ?_ (congrArg _ h1).symm)
  refine Eq.trans ?_ (Stacks.Chow.GenuineChern.gysinChowOfInvertible_firstChernClassCapChow
    (Stacks.Chow.fieldChowSituation k) p a (Stacks.AlgebraicGeometry.Scheme.unitModule X) g N _).symm
  exact congrArg (Stacks.Chow.firstChernClassCapChow (Stacks.Chow.fieldChowSituation k) a
    (I.subschemeι ≫ p) ((Scheme.Modules.pullback I.subschemeι).obj N)) hγ

end HodgeAtoms.Chow
