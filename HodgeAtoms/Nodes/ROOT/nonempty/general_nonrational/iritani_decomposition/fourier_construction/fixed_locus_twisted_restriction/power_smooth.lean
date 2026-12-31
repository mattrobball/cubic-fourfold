module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_paste
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- The zeroth power has invertible structure map. -/
theorem bigJFixed_power_zero (Y : Over SC) : IsIso (schemePower Y 0).hom := by
  let g : SC ⟶ widePullback SC (fun _ : Fin 0 => Y.left) (fun _ => Y.hom) :=
    WidePullback.lift (𝟙 SC) (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
  have h : g ≫ WidePullback.base (fun _ : Fin 0 => Y.hom) = 𝟙 SC :=
    WidePullback.lift_base _ _ _ _
  refine ⟨⟨g, ?_, h⟩⟩
  apply WidePullback.hom_ext (arrows := fun _ : Fin 0 => Y.hom)
  · exact fun i => i.elim0
  · change (WidePullback.base (fun _ : Fin 0 => Y.hom) ≫ g) ≫ WidePullback.base (fun _ : Fin 0 => Y.hom) = 𝟙 _ ≫ WidePullback.base (fun _ : Fin 0 => Y.hom)
    rw [Category.assoc, h, Category.id_comp,Category.comp_id]

/-- Smoothness of the structure map persists for arbitrary finite powers. -/
theorem bigJFixed_power_smooth (Y : Over SC) [Smooth Y.hom] (n : ℕ) :
    Smooth (schemePower Y n).hom := by
  induction n with
  | zero =>
    have := bigJFixed_power_zero Y
    infer_instance
  | succ n ih =>
    obtain ⟨p,hp,_⟩ := bigJFixed_power_split Y n
    have : Smooth p.left := MorphismProperty.of_isPullback hp.flip (inferInstance : Smooth Y.hom)
    rw [← Over.w p]
    infer_instance

end HodgeAtoms
