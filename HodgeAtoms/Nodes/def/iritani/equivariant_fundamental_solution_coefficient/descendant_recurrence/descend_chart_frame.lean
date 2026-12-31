module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

/-- Descend an overlap-compatible frame and retain its naturality under ambient arrows. -/
theorem descend_chart_frame
    {S : Scheme.{0}} (Q : StackOver S) (L : StackFiniteLocallyFreeModule Q.X)
    (y : Q.X.toSchPseudofunctor.CoGrothendieck)
    (s : L.carrier.val.obj (op y))
    (hz :     ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
      let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
      ∀ f : w ⟶ y, L.carrier.val.map f.op s ≠ 0)
    (hcompat : ∀ (w : Q.X.toSchPseudofunctor.CoGrothendieck) (f g : w ⟶ y),
      L.carrier.val.map f.op s = L.carrier.val.map g.op s)
    (X : StackInGroupoids.{0}) (jQ : StackInGroupoids.Hom X Q.X)
    (hcov :     ∀ x : X.toSchPseudofunctor.CoGrothendieck,
      ∃ (w : Q.X.toSchPseudofunctor.CoGrothendieck)
        (p : w ⟶ (Pseudofunctor.CoGrothendieck.map jQ).obj x) (_ : w ⟶ y),
        Flat p.base ∧ LocallyOfFinitePresentation p.base ∧ Surjective p.base) :
      ∃ s : ∀ u : X.toSchPseudofunctor.CoGrothendieck,
        L.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map jQ).obj u)),
        (∀ {u₁ u₂ : X.toSchPseudofunctor.CoGrothendieck} (b : u₁ ⟶ u₂),
          L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map jQ).map b).op (s u₂) = s u₁) ∧
        (∀ {u₁ u₂ : X.toSchPseudofunctor.CoGrothendieck}
          (θ : (Pseudofunctor.CoGrothendieck.map jQ).obj u₁ ⟶
            (Pseudofunctor.CoGrothendieck.map jQ).obj u₂)
          (h : u₁.base = u₂.base),
          θ.base = eqToHom h → L.carrier.val.map θ.op (s u₂) = s u₁) ∧
        (∀ (K : Type) [Field K]
          (x : X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
          s ⟨Spec (CommRingCat.of K), x⟩ ≠ 0) := by
  let J := (Pseudofunctor.CoGrothendieck.forget Q.X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let F : Q.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type :=
    L.carrier.val.presheaf ⋙ forget AddCommGrpCat
  let j := Pseudofunctor.CoGrothendieck.map jQ
  -- Use the whole sieve of arrows whose domains map to the chart.
  let R (x : X.toSchPseudofunctor.CoGrothendieck) : Sieve (j.obj x) :=
    { arrows := fun w _ => Nonempty (w ⟶ y)
      downward_closed := by
        intro w v f ⟨a⟩ g
        exact ⟨g ≫ a⟩ }
  have hF (x : X.toSchPseudofunctor.CoGrothendieck) :
      Presieve.IsSheafFor F (R x).arrows := by
    obtain ⟨w,p,a,hp,hl,hs⟩ := hcov x
    have hS : Sieve.generate (Presieve.singleton p) ∈ J (j.obj x) := by
      refine Precoverage.generate_mem_toGrothendieck ?_
      rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
        Presieve.map_singleton]
      exact Precoverage.generate_mem_toGrothendieck
        (Scheme.Hom.singleton_mem_fppfPrecoverage p.base)
    have hcomp : Presheaf.IsSheaf J F :=
      Presheaf.isSheaf_comp_of_isSheaf J L.carrier.val.presheaf (forget AddCommGrpCat)
        L.carrier.isSheaf
    apply (isSheaf_iff_isSheaf_of_type J F).mp hcomp
    refine J.superset_covering ?_ hS
    rintro z _ ⟨_,g,_,hb,rfl⟩
    cases hb
    exact ⟨g ≫ a⟩
  have glue (x : X.toSchPseudofunctor.CoGrothendieck) :
      ∃ b : L.carrier.val.obj (op (j.obj x)),
        ∀ (w : Q.X.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ j.obj x) (a : w ⟶ y),
          L.carrier.val.map p.op b = L.carrier.val.map a.op s := by
    let lift := fun {w : Q.X.toSchPseudofunctor.CoGrothendieck} {p : w ⟶ j.obj x}
      (hp : (R x).arrows p) => Classical.choice (show Nonempty (w ⟶ y) from hp)
    let fam : Presieve.FamilyOfElements F (R x).arrows :=
      fun _ _ hp => L.carrier.val.map (lift hp).op s
    have hc : fam.Compatible := by
      intro w v z f g p q hp hq _
      exact ((specSectionScalar_map_comp L f (lift hp) s).trans
        (hcompat z _ (g ≫ lift hq))).trans (specSectionScalar_map_comp L g (lift hq) s).symm
    obtain ⟨b,hb,_⟩ := hF x fam hc
    refine ⟨b,fun w p a => ?_⟩
    have hp : (R x).arrows p := ⟨a⟩
    exact (hb p hp).trans (hcompat w (lift hp) a)
  choose b hb using glue
  have nat {x x' : X.toSchPseudofunctor.CoGrothendieck} (f : j.obj x ⟶ j.obj x') :
      L.carrier.val.map f.op (b x') = b x := by
    refine (hF x).isSeparatedFor
      (fun _ g _ => F.map g.op (L.carrier.val.map f.op (b x'))) _ _ (fun _ _ _ => rfl) ?_
    intro w g hg
    obtain ⟨a⟩ := (show Nonempty (w ⟶ y) from hg)
    symm
    exact ((specSectionScalar_map_comp L g f (b x')).trans (hb x' w (g ≫ f) a)).trans
      (hb x w g a).symm
  refine ⟨b,fun f => nat (j.map f),fun θ _ _ => nat θ,?_⟩
  intro K _ x h
  let X₀ : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of K),x⟩
  obtain ⟨w,p,a,_,_,hs⟩ := hcov X₀
  obtain ⟨k₀⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of K)))
  obtain ⟨pt,_⟩ := hs.surj k₀
  let i := w.base.fromSpecResidueField pt
  let z := (Q.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj w.fiber
  let Z : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (w.base.residueField pt),z⟩
  let r : Z ⟶ w := ⟨i,𝟙 _⟩
  apply hz (w.base.residueField pt) z (r ≫ a)
  rw [← hb X₀ Z (r ≫ p) (r ≫ a)]
  change b X₀ = 0 at h
  rw [h,map_zero]
  rfl

end HodgeAtoms.Stack
