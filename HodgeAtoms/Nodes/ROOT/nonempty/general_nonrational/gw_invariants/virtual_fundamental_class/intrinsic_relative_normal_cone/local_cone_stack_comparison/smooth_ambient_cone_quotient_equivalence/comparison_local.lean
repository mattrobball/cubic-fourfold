module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison.instSheafifyCmp HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison.instLocallyBijectiveCmp HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison.instSheafifyCmpAll HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison.instLocallyBijectiveCmpAll

/-- The induced strong transformation `F : S'.Q ⟶ S.Q` is locally essentially surjective
for the fppf topology. -/
theorem F_isLocallyEssSurj : D.F.IsLocallyEssSurj (Scheme.fppfTopology.over X) := by
  let J := Scheme.fppfTopology.over X
  constructor
  intro T z
  have hzFac : NormalConeFactors J S.A S.B S.δ (yoneda.obj S.H) S.jB T z.obj :=
    (normalConeObjectProperty_prop J S.A S.B S.δ (yoneda.obj S.H) S.jB ⟨op T⟩ z.obj).mp z.property
  rcases hzFac with ⟨lift_z, hfac_z, _⟩
  -- Build a covering sieve `R ∈ J T` of objects over which `z` lifts to `S'.Q`
  let R : Sieve T :=
    { arrows := fun W f =>
        ∃ (xW : S'.Q.obj ⟨op W⟩),
          Nonempty ((D.F.app ⟨op W⟩).toFunctor.obj xW ≅ (S.Q.map f.op.toLoc).toFunctor.obj z)
      downward_closed := fun {W₁ W₂} {f} ⟨xW, ⟨e⟩⟩ u =>
        ⟨(S'.Q.map u.op.toLoc).toFunctor.obj xW,
          ⟨(Cat.Hom.toNatIso (D.F.naturality u.op.toLoc)).app xW ≪≫
            (S.Q.map u.op.toLoc).toFunctor.mapIso e ≪≫
            (Cat.Hom.toNatIso (S.Q.mapComp f.op.toLoc u.op.toLoc)).symm.app z⟩⟩ }
  have hR : R ∈ J T := by
    let Y : {U : Over T // Nonempty (z.obj.torsor.sheaf.obj.obj (op U))} → Over T := fun U => U.val
    have hcov : (Sieve.overEquiv (Over.mk (𝟙 T))) (Sieve.ofObjects Y (Over.mk (𝟙 T))) ∈ J T :=
      (GrothendieckTopology.mem_over_iff J _).mp (z.obj.torsor.coversTop (Over.mk (𝟙 T)))
    refine J.transitive hcov R fun W f hf => ?_
    rw [Sieve.overEquiv_iff] at hf
    rw [Sieve.mem_ofObjects_iff] at hf
    simp only [Category.comp_id] at hf
    rcases hf with ⟨⟨U, hU⟩, ⟨u⟩⟩
    let W_over : Over T := Over.mk f
    let s : z.obj.torsor.sheaf.obj.obj (op W_over) :=
      z.obj.torsor.sheaf.obj.map u.op (Classical.choice hU)
    let b : W ⟶ S.H := lift_z W_over s
    obtain ⟨W', p, c, hFlat, hSurj, hLfp, hcα⟩ := D.exists_fppf_lift_α W b
    have hmem : Sieve.generateSingleton p ∈ J W := by
      rw [GrothendieckTopology.mem_over_iff]
      have := hFlat; have := hSurj; have := hLfp
      refine Scheme.fppfTopology.superset_covering ?_
        (Precoverage.generate_mem_toGrothendieck p.left.singleton_mem_fppfPrecoverage)
      rintro Z k ⟨Y, g, f', hsing, rfl⟩
      cases hsing
      rw [Sieve.overEquiv_iff]
      refine ⟨Over.homMk g ?_, ?_⟩
      · simp [Category.assoc]
      · ext1; rfl
    refine J.superset_covering ?_ hmem
    rintro Z k ⟨m, rfl⟩
    let WZ : Over T := Over.mk ((m ≫ p) ≫ f)
    let hZ : WZ ⟶ W_over := Over.homMk (m ≫ p) rfl
    let sZ := z.obj.torsor.sheaf.obj.map hZ.op s
    have hjb : S.jB Z ((m ≫ c) ≫ D.α) = z.obj.toB WZ sZ := by
      have hb : S.jB W b = z.obj.toB W_over s := hfac_z W_over s
      rw [Category.assoc, hcα, ← Category.assoc, S.jB_comp, hb]
      exact z.obj.toB_natural hZ s
    refine ⟨S'.trivialQuotObj Z (m ≫ c),
      ⟨D.trivialQuotObjPushIso Z (m ≫ c) ≪≫ S.trivialQuotIsoOfSection z WZ sZ ((m ≫ c) ≫ D.α) hjb⟩⟩
  exact ⟨R, hR, fun _ _ hf => hf⟩

end ConeQuotientComparison

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
