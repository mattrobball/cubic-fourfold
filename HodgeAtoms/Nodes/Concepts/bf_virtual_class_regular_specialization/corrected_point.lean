module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_correction
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_embedding
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_correctedPoint {C N W C₀ Y' D₀ Z Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom C W) (b : StackInGroupoids.Hom N C₀)
    (p : StackInGroupoids.Hom N W) (π : StackInGroupoids.Hom C₀ Y')
    (t : StackInGroupoids.Hom W Y') (i : StackInGroupoids.Hom Y' Y)
    (w : StackInGroupoids.Hom W Z) (g : StackInGroupoids.Hom Z Y)
    (v : StackInGroupoids.Hom C₀ D₀) (P : StackInGroupoids.Hom D₀ Y)
    (A : map b ⋙ map π ≅ map p ⋙ map t) (hA : ∀ x, (A.hom.app x).base = 𝟙 _)
    (B : map w ⋙ map g ≅ map t ⋙ map i) (hB : ∀ x, (B.inv.app x).base = 𝟙 _)
    (V : map π ⋙ map i ≅ map v ⋙ map P) (hV : ∀ x, (V.hom.app x).base = 𝟙 _)
    (μ : map q ⋙ map t ⟶ map q ⋙ map t) (hμ : ∀ x, (μ.app x).base = 𝟙 _)
    {U T : Scheme.{u}} (k : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion k]
    {J : StackInGroupoids.Hom (schemeStack U) W}
    {c : StackInGroupoids.Hom (schemeStack k.normalCone) C}
    (a : (map q).obj (schemePointObject c) ⟶ schemePointObject J)
    (ha : a.base = k.normalConeToBase)
    (y : N.toSchPseudofunctor.CoGrothendieck) (r : (map p).obj y ⟶ schemePointObject J) :
    ∃ θ : (map P).obj ((map v).obj ((map b).obj y)) ⟶ (map g).obj ((map w).obj ((map p).obj y)),
      θ.base = 𝟙 _ ∧
      ∀ {n : N.toSchPseudofunctor.CoGrothendieck} {j : W.toSchPseudofunctor.CoGrothendieck}
        {z : Z.toSchPseudofunctor.CoGrothendieck} {u : Y.toSchPseudofunctor.CoGrothendieck}
        {d : D₀.toSchPseudofunctor.CoGrothendieck}
        (m : (map p).obj n ⟶ j) (β : (map w).obj j ⟶ z) (R : (map g).obj z ⟶ u)
        (l : (map P).obj d ⟶ u) (X : (map v).obj ((map b).obj n) ⟶ d)
        (γ : (map t).obj j ⟶ (map t).obj j),
        (map P).map X ≫ l = V.inv.app ((map b).obj n) ≫
          (map i).map (A.hom.app n ≫ (map t).map m ≫ γ) ≫ B.inv.app j ≫ (map g).map β ≫ R →
        (∀ (x : C.toSchPseudofunctor.CoGrothendieck) (s : (map q).obj x ⟶ j),
          μ.app x ≫ (map t).map s = (map t).map s ≫ γ) →
        ∀ f : y ⟶ n,
          (map P).map ((map v).map ((map b).map f) ≫ X) ≫ l =
            θ ≫ (map g).map ((map w).map ((map p).map f ≫ m) ≫ β) ≫ R := by
  obtain ⟨δ,hδ,ed⟩ := regularSpecialization_pointCorrection q t μ hμ k a ha ((map p).obj y) r
  refine ⟨V.inv.app ((map b).obj y) ≫ (map i).map (A.hom.app y ≫ δ) ≫ B.inv.app ((map p).obj y),?_,?_⟩
  · have H : (V.inv.app ((map b).obj y)).base = 𝟙 y.base := by
      have he : (V.hom.app ((map b).obj y)).base ≫ (V.inv.app ((map b).obj y)).base = 𝟙 _ :=
        congrArg (fun f => f.base) (V.hom_inv_id_app ((map b).obj y))
      rw [hV] at he
      exact (Category.id_comp (show y.base ⟶ y.base from (V.inv.app ((map b).obj y)).base)).symm.trans he
    change (V.inv.app ((map b).obj y)).base ≫ ((A.hom.app y).base ≫ δ.base) ≫
      (B.inv.app ((map p).obj y)).base = _
    rw [H,hA,hδ,hB]
    change 𝟙 y.base ≫ (𝟙 y.base ≫ 𝟙 y.base) ≫ 𝟙 y.base = 𝟙 y.base
    simp
  intro n j z u d m β R l X γ hx hg f
  have nv : (map P).map ((map v).map ((map b).map f)) ≫ V.inv.app ((map b).obj n) =
      V.inv.app ((map b).obj y) ≫ (map i).map ((map π).map ((map b).map f)) :=
    V.inv.naturality ((map b).map f)
  have na : (map π).map ((map b).map f) ≫ A.hom.app n =
      A.hom.app y ≫ (map t).map ((map p).map f) := A.hom.naturality f
  have nb : (map i).map ((map t).map ((map p).map f ≫ m)) ≫ B.inv.app j =
      B.inv.app ((map p).obj y) ≫ (map g).map ((map w).map ((map p).map f ≫ m)) :=
    B.inv.naturality _
  have key : (map π).map ((map b).map f) ≫ A.hom.app n ≫ (map t).map m ≫ γ =
      (A.hom.app y ≫ δ) ≫ (map t).map ((map p).map f ≫ m) := by
    rw [← Category.assoc,na,Category.assoc,← Category.assoc _ _ γ,
      ← Functor.map_comp,Category.assoc,ed _ _ _ hg]
  rw [Functor.map_comp,Category.assoc,hx,← Category.assoc,nv,Category.assoc,
    ← Category.assoc ((map i).map _),← Functor.map_comp,key,Functor.map_comp,
    Category.assoc,← Category.assoc _ (B.inv.app j),nb]
  simp only [Category.assoc,Functor.map_comp]
end HodgeAtoms.Stack
