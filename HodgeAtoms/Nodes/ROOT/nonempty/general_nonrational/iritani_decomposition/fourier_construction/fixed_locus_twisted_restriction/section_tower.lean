module
public import HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_sections

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "vars(" A ")" =>
  (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
local notation "pair(" R ")" =>
  (Arrow.leftFunc ⋙ Under.forget R ⋙ forget CommRingCat).prod'
    (Arrow.rightFunc ⋙ Under.forget R ⋙ forget CommRingCat)
local notation "atPair(" i ")" =>
  (((evaluation _ (Type _)).obj i).prod ((evaluation _ (Type _)).obj i))

/-- Across any map of coefficient rings on two sites, a map of the
evaluated towers extends to their augmented polynomial resolutions. Each
new pair of variable sets maps by the preceding stage on sections. -/
theorem bigJFixed_section_tower {C D : Type w} [SmallCategory C] [SmallCategory D]
    (A : Cᵒᵖ ⥤ CommRingCat.{w}) (B : Dᵒᵖ ⥤ CommRingCat.{w}) :
    ∃ (L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)) (a : L ⊣ vars(A))
      (M : (Dᵒᵖ ⥤ Type w) × (Dᵒᵖ ⥤ Type w) ⥤ Arrow (Under B)) (b : M ⊣ vars(B)),
      towerResolution A = a.toComonad.augmentedSimplicialResolution ∧
      towerResolution B = b.toComonad.augmentedSimplicialResolution ∧
      ∀ (i : Cᵒᵖ) (j : Dᵒᵖ) (α : A.obj i ⟶ B.obj j),
        let U := (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
        let F := (Under.post (X := B) ((evaluation _ _).obj j) ⋙ Under.map α).mapArrow
        let G := a.toComonad
        let H := b.toComonad
        let W := pair(A.obj i)
        ∀ (X : Arrow (Under A)) (Y : Arrow (Under B)) (f : U.obj X ⟶ F.obj Y),
        ∃ p : ∀ n, U.obj ((G.resolutionStage n).obj X) ⟶ F.obj ((H.resolutionStage n).obj Y),
          p 0 = f ∧ (∀ n, atPair(i).map (a.unit.app (vars(A).obj ((G.resolutionStage n).obj X))) ≫
            W.map (p (n+1)) = W.map (p n) ≫
            atPair(j).map (b.unit.app (vars(B).obj ((H.resolutionStage n).obj Y)))) ∧
          ∃ r : G.simplicialResolution.obj X ⋙ U ⟶ H.simplicialResolution.obj Y ⋙ F,
            (∀ n, U.map ((G.simplicialResolutionAugmentation X).app n) ≫ f =
              r.app n ≫ F.map ((H.simplicialResolutionAugmentation Y).app n)) ∧
            ∀ n, r.app (op (SimplexCategory.mk n)) = p (n+1) := by
  obtain ⟨L,a,ha,free⟩ := bigJFixed_free_sections A
  obtain ⟨M,b,hb,_⟩ := bigJFixed_free_sections B
  refine ⟨L,a,M,b,ha,hb,?_⟩
  intro i j α U F G H W X Y f
  let l := fun Z => atPair(i).map (a.unit.app (vars(A).obj Z))
  let r := fun Z => atPair(j).map (b.unit.app (vars(B).obj Z))
  refine bigJFixed_tower_lift G H U F W l r ?_ ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro Z T m
    obtain ⟨v,hv,uniq⟩ := free (vars(A).obj Z) i T m.1 m.2
    refine ⟨v, Prod.ext (by ext x; exact hv.1 x) (by ext x; exact hv.2 x), ?_⟩
    intro g hg
    apply uniq
    exact ⟨fun x => congrArg (fun k => k.1 x) hg, fun y => congrArg (fun k => k.2 y) hg⟩
  · intro Z Z' m
    have h := congrArg (atPair(i).map) (a.unit.naturality (vars(A).map m))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h.symm
  · intro Z Z' m
    have h := congrArg (atPair(j).map) (b.unit.naturality (vars(B).map m))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h.symm
  · intro Z
    have h := congrArg (atPair(i).map) (a.right_triangle_components Z)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  · intro Z
    have h := congrArg (atPair(j).map) (b.right_triangle_components Z)
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  · intro Z
    have h := congrArg (atPair(i).map) (a.unit.naturality (a.unit.app (vars(A).obj Z)))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h.symm
  · intro Z
    have h := congrArg (atPair(j).map) (b.unit.naturality (b.unit.app (vars(B).obj Z)))
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h.symm

end HodgeAtoms.Stack
