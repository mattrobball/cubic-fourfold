module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cotan_step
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

/-- A projection through the tail gives a factorization over the same
target, with an invertible comparison of its two possible sources. -/
theorem bigJFixed_cotan_factor {Y X W : Scheme.{0}}
    {p : Y ⟶ SC} {q : X ⟶ SC} {k : W ⟶ SC}
    (x : X ⟶ Y) (t : W ⟶ X) (z : W ⟶ Y) (hz : t ≫ x = z)
    (ex : (sm x ≫ sm p : rep X ⟶ rep SC) ≅ sm q ≫ 𝟙 (rep SC))
    (e : (sm t ≫ sm q : rep W ⟶ rep SC) ≅ sm k ≫ 𝟙 (rep SC))
    (ei : (sm z ≫ sm p : rep W ⟶ rep SC) ≅ sm k ≫ 𝟙 (rep SC))
    (P : RelativeDmCotangentPresentation (sm p)) (Q : RelativeDmCotangentPresentation (sm q))
    (L : RelativeDmCotangentPresentation (sm k))
    {C : Type*} [Category* C] (F : DerivedCategory (DifferentialStackModules (schemeStack W)) ⥤ C) :
    let A := P.cotangentObject (dm Y) bas
    let H := dmStackDerivedPullback (sm t) (dm X) (dm W)
    ∃ j : F.obj ((dmStackDerivedPullback (sm z) (dm Y) (dm W)).obj A) ≅
        F.obj (H.obj ((dmStackDerivedPullback (sm x) (dm Y) (dm X)).obj A)),
      F.map (RelativeDmCotangentDescent (dm Y) (dm W) bas bas (sm p) (sm k)
        (sm z) (𝟙 _) ei P L).val = j.hom ≫
      F.map (H.map (RelativeDmCotangentDescent (dm Y) (dm X) bas bas (sm p) (sm q)
        (sm x) (𝟙 _) ex P Q).val) ≫
      F.map (RelativeDmCotangentDescent (dm X) (dm W) bas bas (sm q) (sm k)
        (sm t) (𝟙 _) e Q L).val := by
  intro A H
  have he : sm z = (sm t ≫ sm x : rep W ⟶ rep Y) :=
    (congrArg schemeStackMap hz.symm).trans (schemeStackMap_comp_eq t x)
  generalize sm z = w at ei he ⊢
  subst w
  refine ⟨F.mapIso ((dmDerivedPullbackCompIso (sm x) (sm t) (dm Y) (dm X) (dm W)).app A),?_⟩
  rw [bigJFixed_cotan_paste (dm W) bas x (sm t) (𝟙 _) ex e ei P Q L, F.map_comp,F.map_comp]
  rfl

end HodgeAtoms
