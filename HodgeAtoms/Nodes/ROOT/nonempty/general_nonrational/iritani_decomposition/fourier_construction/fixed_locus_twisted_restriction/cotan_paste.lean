module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_binary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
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

/-- A scheme projection over the base gives a cotangent square over the identity. -/
theorem bigJFixed_cotan_cell {X Y : Scheme.{0}} (x : X ⟶ Y) (p : Y ⟶ SC)
    (q : X ⟶ SC) (hx : x ≫ p = q) :
    Nonempty ((sm x ≫ sm p : rep X ⟶ rep SC) ≅ sm q ≫ 𝟙 (rep SC)) := by
  refine ⟨eqToIso ?_⟩
  exact ((schemeStackMap_comp_eq x p).symm.trans (congrArg schemeStackMap hx)).trans
    (@Category.comp_id StackInGroupoids.{0} _ (schemeStack X) (schemeStack SC) (sm q)).symm

/-- Pasting a projection square with a test square computes the prescribed
component map. The test cells may be chosen independently. -/
theorem bigJFixed_cotan_paste {X Y : Scheme.{0}} {W D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hD : IsAlgebraicStack D)
    {p : Y ⟶ SC} {q : X ⟶ SC} {k : St W ⟶ St D}
    (x : X ⟶ Y) (t : St W ⟶ rep X) (b : St D ⟶ rep SC)
    (ex : (sm x ≫ sm p : rep X ⟶ rep SC) ≅ sm q ≫ 𝟙 (rep SC))
    (e : t ≫ sm q ≅ k ≫ b) (ei : (t ≫ sm x) ≫ sm p ≅ k ≫ b)
    (P : RelativeDmCotangentPresentation (sm p)) (Q : RelativeDmCotangentPresentation (sm q))
    (L : RelativeDmCotangentPresentation k) :
    (RelativeDmCotangentDescent (dm Y) hW bas hD (sm p) k (t ≫ sm x) b ei P L).val =
      (dmDerivedPullbackCompIso (sm x) t (dm Y) (dm X) hW).hom.app (P.cotangentObject (dm Y) bas) ≫
      (dmStackDerivedPullback t (dm X) hW).map
        (RelativeDmCotangentDescent (dm Y) (dm X) bas bas (sm p) (sm q) (sm x) (𝟙 _) ex P Q).val ≫
      (RelativeDmCotangentDescent (dm X) hW bas hD (sm q) k t b e Q L).val := by
  refine Eq.trans ?_ (relativeDmCotangentDescent_comp (dm Y) (dm X) hW bas bas hD
    (e := ex) (e' := e) P Q L)
  have replace (b' : St D ⟶ rep SC) (h : b' = b)
      (e' : (t ≫ sm x) ≫ sm p ≅ k ≫ b') :
      (RelativeDmCotangentDescent (dm Y) hW bas hD (sm p) k (t ≫ sm x) b ei P L).val =
      (RelativeDmCotangentDescent (dm Y) hW bas hD (sm p) k (t ≫ sm x) b' e' P L).val := by
    subst b'
    rw [schemeStack_cell_eq e' ei]
  exact replace _ (@Category.comp_id StackInGroupoids.{0} _ D (schemeStack SC) b) _

end HodgeAtoms
