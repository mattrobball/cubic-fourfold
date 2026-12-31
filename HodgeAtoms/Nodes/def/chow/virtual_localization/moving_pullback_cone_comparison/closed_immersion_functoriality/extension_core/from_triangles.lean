module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presentation_exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.induced_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.quotient_epi
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false in
/-- A comparison square between the first arrows of the obstruction and cotangent
triangles induces a conormal quotient together with its chart presentation and cone embedding. -/
theorem coneSpecialization_of_triangles {k : Type} [Field k]
    {W M : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (w : StackOver.Hom W M) (closed : HodgeAtoms.Stack.IsClosedImmersion w.left)
    (c : ℕ) (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    {S T : Triangle (DerivedCategory (DifferentialStackModules W.X))}
    (hS : S ∈ distTriang _) (hT : T ∈ distTriang _)
    (a : S.obj₁ ⟶ T.obj₁) (b : S.obj₂ ⟶ T.obj₂) (comm : S.mor₁ ≫ b = a ≫ T.mor₁)
    (hb : Epi ((DerivedCategory.homologyFunctor _ (-1)).map b))
    (ha : Epi ((DerivedCategory.homologyFunctor _ 0).map a))
    (hm : Mono ((DerivedCategory.homologyFunctor _ 0).map b))
    (s : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅
        (DerivedCategory.homologyFunctor _ (-1)).obj S.obj₃)
    (t : (DerivedCategory.homologyFunctor _ (-1)).obj T.obj₃ ≅ dmConormalModule w.left hM.1 hW.1) :
    ∃ (φ : S ⟶ T) (ν : StackConormalSurjection w.left N)
      (G : NormalConeEmbeddingInBundle w hW c
        (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N)),
      φ.hom₁ = a ∧ φ.hom₂ = b ∧
      ConormalSurjectionPresents ν (s.hom ≫ (DerivedCategory.homologyFunctor _ (-1)).map φ.hom₃ ≫ t.hom) ∧
      G.IsInducedBy (𝟙 M.X.toSchPseudofunctor)
        (λ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
          (ρ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm) ν := by
  obtain ⟨φ, e₁, e₂, epi⟩ := coneSpecialization_quotientEpi hS hT a b comm (-1) 0 rfl hb ha hm
  obtain ⟨ν, hν⟩ := exists_conormalSurjection_presents hW.1 hM.1 closed N
    (s.hom ≫ (DerivedCategory.homologyFunctor _ (-1)).map φ.hom₃ ≫ t.hom) (by infer_instance)
  obtain ⟨G, hG⟩ := coneSpecialization_inducedEmbedding hW hM w closed c N hN ν
  exact ⟨φ, ν, G, e₁, e₂, hν, hG⟩

end HodgeAtoms
