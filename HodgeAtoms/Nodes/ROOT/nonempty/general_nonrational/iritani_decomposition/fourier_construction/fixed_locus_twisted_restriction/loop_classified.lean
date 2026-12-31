module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_marked_lift
import HodgeAtoms.Nodes.def.stack_layer.total_cartesian_square
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor (CoGrothendieck)
namespace HodgeAtoms.Stack
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "cm(" x ")" => CoGrothendieck.map x

/-- A normalized automorphism of the marked family gives an inverse loop on its base. -/
theorem bigJFixed_loop_classified {W Q B C : StackInGroupoids.{0}}
    {n : ℕ} {q : StackInGroupoids.Hom C B}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (μ : CurveStackModel n q s) (d : St W ⟶ St B) (w : St Q ⟶ St W)
    (L : cm(d ≫ μ.b) ≅ cm(d ≫ μ.b))
    (hb : ∀ z, (L.hom.app z).base = 𝟙 z.base)
    (hw : ∀ z, L.hom.app (cm(w).obj z) = 𝟙 _) :
    ∃ η : d ≅ d, Bicategory.whiskerLeftIso w η = Iso.refl _ ∧
      ∀ V (x : (St W).obj ⟨op V⟩),
        cm(μ.b).map ((CoGrothendieck.ι (St B) V).map
          ((η.inv.as.app ⟨op V⟩).toNatTrans.app x)) = L.hom.app ⟨V,x⟩ := by
  obtain ⟨e,he⟩ := exists_strongTransIso_of_total (d ≫ μ.b) (d ≫ μ.b) L hb
  obtain ⟨η,hη⟩ := bigJFixed_loop_marked_lift μ d e
  refine ⟨η.symm,?_,?_⟩
  · apply Iso.ext_inv
    ext V x
    obtain ⟨⟨V⟩⟩ := V
    let y := (w.app ⟨op V⟩).toFunctor.obj x
    change (η.hom.as.app ⟨op V⟩).toNatTrans.app y = 𝟙 _
    have := μ.base_equiv ⟨op V⟩
    apply ((μ.b.app ⟨op V⟩).toFunctor.prod' (s.app ⟨op V⟩).toFunctor).map_injective
    refine Prod.ext ?_ Discrete.hom_eq
    change (μ.b.app ⟨op V⟩).toFunctor.map _ = (μ.b.app ⟨op V⟩).toFunctor.map _
    rw [hη,CategoryTheory.Functor.map_id]
    have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := markedCurveStack n) V
    apply (CoGrothendieck.ι (markedCurveStack n) V).map_injective
    exact (he V y).trans ((hw ⟨V,x⟩).trans ((CoGrothendieck.ι (markedCurveStack n) V).map_id _).symm)
  · intro V x
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
    exact (congrArg (CoGrothendieck.ι (markedCurveStack n) V).map (hη _ x)).trans (he V x)
end HodgeAtoms.Stack
