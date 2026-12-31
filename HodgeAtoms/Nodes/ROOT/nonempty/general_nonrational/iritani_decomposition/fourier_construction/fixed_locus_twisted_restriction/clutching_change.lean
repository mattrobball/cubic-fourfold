module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- On a common matching stack the absolute-to-relative cotangent arrow
for the cut base factors through that for the uncut base. The intervening
arrow is descent for the clutching square with identity on the source. -/
theorem bigJFixed_clutching_change
    {B : Scheme.{0}} {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack (schemeStack B))
    {f : St X ⟶ St (schemeStack B)} {p : St X ⟶ St C} {q : St X ⟶ St D}
    {s : St C ⟶ St (schemeStack B)} {t : St D ⟶ St (schemeStack B)}
    {a : 𝟙 (St X) ≫ f ≅ p ≫ s} {b : 𝟙 (St X) ≫ f ≅ q ≫ t}
    (γ : St D ⟶ St C) (hγ : γ ≫ s ≅ t)
    (e : 𝟙 (St X) ≫ p ≅ q ≫ γ)
    {F : RelativeDmCotangentPresentation f}
    {G : RelativeDmCotangentPresentation p} {R : RelativeDmCotangentPresentation q}
    (u : RelativeDmCotangentPresentationMap F G (𝟙 (St X)) s a)
    (v : RelativeDmCotangentPresentationMap F R (𝟙 (St X)) t b) :
    relativeDmCotangentChangeBaseMap s a u hX hC hB ≫
      (dmDerivedPullbackIdentityIso X hX).inv.app (G.cotangentObject hX hC) ≫
      (RelativeDmCotangentDescent hX hX hC hD p q (𝟙 (St X)) γ e G R).val =
      relativeDmCotangentChangeBaseMap t b v hX hD hB := by
  let z := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  have hz := (relativeDmCotangent_pasting hX hX hX hB hB hB
    (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) z z F F F).1
  have h := relativeDmCotangentChangeBaseMap_baseChange_square hX hX hC hD hB hB
    f f p q s t a b (𝟙 _) γ (𝟙 _) (hγ ≪≫ (Bicategory.rightUnitor t).symm)
    e z F F G R u v
  rw [hz] at h
  let i := dmDerivedPullbackIdentityIso X hX
  have hn := i.inv.naturality (relativeDmCotangentChangeBaseMap s a u hX hC hB)
  simp only [Functor.id_map] at hn
  rw [← Category.assoc, hn, Category.assoc]
  refine (congrArg (i.inv.app (F.cotangentObject hX hB) ≫ ·) h).trans ?_
  exact Iso.inv_hom_id_app_assoc i _ _

end HodgeAtoms.Stack
