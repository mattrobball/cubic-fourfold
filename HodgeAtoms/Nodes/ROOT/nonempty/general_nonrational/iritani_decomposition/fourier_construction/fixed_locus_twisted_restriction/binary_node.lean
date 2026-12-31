module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_node_descent

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The cotangent section determines a node retract. For any compatible
normalization triangle the ambient second arm identity then gives the
fixed second arm identity for every comparison cell. -/
theorem bigJFixed_binary_node
    {X F Q S D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack S) (hD : IsAlgebraicStack D)
    {x : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor} (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (u : Q.toSchPseudofunctor ⟶ F.toSchPseudofunctor) (d : D.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : i ≫ x ≅ f ≫ 𝟙 S.toSchPseudofunctor)
    (AX : RelativeDmCotangentPresentation x) (AF : RelativeDmCotangentPresentation f)
    (L : RelativeDmCotangentPresentation q)
    {K : D[X]} {J : D[F]} (φX : K ≅ AX.cotangentObject hX hS) (φF : J ≅ AF.cotangentObject hF hS)
    (l : J ⟶ (dmStackDerivedPullback i hX hF).obj K)
    (hl : l ≫ (dmStackDerivedPullback i hX hF).map φX.hom ≫
      (RelativeDmCotangentDescent hX hF hS hS x f i (𝟙 S.toSchPseudofunctor) e AX AF).val = φF.hom)
    (hK : IsBundleComplex K)
    {U V₁ V₂ Y₀ Y₁ Y₂ G : D[Q]} (P : Retract Y₀ U) (R : Retract (Y₁ ⊞ Y₂) (V₁ ⊞ V₂))
    (r₁ : V₁ ⟶ Y₁) (r₂ : V₂ ⟶ Y₂) (hr : R.r = biprod.map r₁ r₂)
    (a : U ⟶ V₁ ⊞ V₂) (ha : a ≫ R.r ≫ R.i = P.r ≫ P.i ≫ a)
    (v₁ : V₁ ⟶ (dmStackDerivedPullback (u ≫ i) hX hQ).obj (complexDual K))
    (v₂ : V₂ ⟶ (dmStackDerivedPullback (u ≫ i) hX hQ).obj (complexDual K))
    (w₁ : Y₁ ⟶ (dmStackDerivedPullback u hF hQ).obj (complexDual J))
    (w₂ : Y₂ ⟶ (dmStackDerivedPullback u hF hQ).obj (complexDual J))
    (Θ : G ≅ complexDual Y₀) (ψ : complexDual U ⟶ L.cotangentObject hQ hD)
    (ψ₀ : G ⟶ L.cotangentObject hQ hD)
    (hψ : Θ.inv ≫ ψ₀ = complexDualMap P.r ≫ ψ)
    (amb : ∀ c : (u ≫ i) ≫ x ≅ q ≫ (d ≫ 𝟙 S.toSchPseudofunctor),
      pullbackToDual hQ hX (u ≫ i) K ≫ complexDualMap (a ≫ biprod.snd ≫ v₂) ≫ ψ =
        (dmStackDerivedPullback (u ≫ i) hX hQ).map φX.hom ≫
          (RelativeDmCotangentDescent hX hQ hS hD x q (u ≫ i) (d ≫ 𝟙 S.toSchPseudofunctor) c AX L).val) :
    let c := dmDerivedPullbackCompIso i u hX hF hQ
    let H := dmStackDerivedPullback u hF hQ
    let p := (RelativeDmCotangentDescent hX hF hS hS x f i (𝟙 S.toSchPseudofunctor) e AX AF).val
    ∃ N : Retract (H.obj (complexDual J)) ((dmStackDerivedPullback (u ≫ i) hX hQ).obj (complexDual K)),
      N.r = c.hom.app (complexDual K) ≫ H.map (dualPullback hX hF i K ≫ complexDualMap l) ∧
      N.i ≫ c.hom.app (complexDual K) ≫ H.map (dualPullback hX hF i K) =
        H.map (complexDualMap ((dmStackDerivedPullback i hX hF).map φX.hom ≫ p ≫ φF.inv)) ∧
      ∀ (_ : biprod.desc v₁ (-v₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc v₁ (-v₂))
        (_ : R.i ≫ biprod.desc v₁ (-v₂) ≫ N.r = biprod.desc w₁ (-w₂))
        (dt : u ≫ f ≅ q ≫ d),
    (pullbackToDual hQ hF u J ≫ complexDualMap w₂ ≫
      complexDualMap ((P.i ≫ a ≫ R.r) ≫ biprod.snd) ≫ Θ.inv) ≫ ψ₀ =
      (dmStackDerivedPullback u hF hQ).map φF.hom ≫
        (RelativeDmCotangentDescent hF hQ hS hD f q u d dt AF L).val := by
  intro c H p
  obtain ⟨N,hN,hi,hk,hsplit,value⟩ := bigJFixed_nodeProjection hX hF hQ u i l φX φF p hl hK
  refine ⟨N,hN,hi,?_⟩
  intro hb val dt
  exact bigJFixed_fixed_nodeDescent hX hF hQ hS hD i u d e dt AX AF L φX φF P R a ha
    (biprod.snd ≫ v₂) w₂ N.r (value R r₁ r₂ hr v₁ v₂ w₁ w₂ hb val)
    _ hk hsplit Θ ψ ψ₀ hψ amb

end HodgeAtoms.Stack
