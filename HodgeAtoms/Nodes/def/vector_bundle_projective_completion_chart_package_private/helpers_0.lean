module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso
import Mathlib.Topology.Sheaves.Flasque
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeQuot
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveCompletionGraphSection_schemeCoord_of_quot

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section ProjectiveCompletionData

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
  {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
  (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)






























/-- Let `F` be a finite locally free sheaf on a scheme `T` with maps `g : 𝒪_T ⟶ F` and
`p : F ⟶ 𝒪_T` such that `g ≫ p = 𝟙`. Let `q : F^∨ ⟶ 𝒪_T^∨` be the dual of `g` (an epimorphism)
and `s : T ⟶ P(F^∨)` the induced section of the projective bundle. Then the pullback along `s`
of the tautological inclusion `𝒪(-1) ⟶ π^* F` followed by `π^* p` is an isomorphism. -/
@[blueprint "projectiveCompletionGraphSection_schemeCoord"]
theorem projectiveCompletionGraphSection_schemeCoord
    {T : Scheme.{u}} (F : FiniteLocallyFreeSheaf T)
    (p : F ⟶ (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    (g : (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T) ⟶ F)
    (hgp : g ≫ p = 𝟙 _)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent F).obj ⟶
      (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).obj)
    (hq : Epi q)
    (hqg : q = (Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent F).obj ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom) :
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    let D := dualQuasicoherent F
    IsIso ((Scheme.Modules.pullback
        (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property)
          (projectiveBundleπ_trivialDual_isIso T) ≫
          @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
            D.obj ODual.obj D.property ODual.property q hq)).map
        (schemeTautologicalIncl F ≫
          (Scheme.Modules.pullback
            (@Scheme.Modules.projectiveBundleπ T D.obj D.property)).map p.hom)) := by
  obtain ⟨hs, ψ, hψ⟩ := projectiveCompletionGraphSection_schemeQuot F q hq
  exact projectiveCompletionGraphSection_schemeCoord_of_quot F p g hgp q hq hqg hs ψ hψ





















end ProjectiveCompletionData

end HodgeAtoms.Stack
