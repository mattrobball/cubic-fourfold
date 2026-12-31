module

public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.of_trans_identity
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a test scheme, the Cartesian coordinate is the scheme coordinate on global
sections followed by the comparison with the big-site carrier. -/
theorem projectiveCompletionCoordA_app
    {S : Scheme.{u}} (X : StackOver S) (hX : IsDeligneMumford X.X)
    {r : ℕ} (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (y : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck) :
    let F := projectiveCompletionBundle X E
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF := stackFiniteLocallyFree_biprod_unit_rank E hE
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F (r + 1) hF
    let x := stackProjTestPoint X hX F_et hF_et y
    let O := stackFiniteLocallyFree_unit X.X
    (projectiveCompletionCoordA X hX E hE).val.app (op y) =
      (projectiveCompletionCoordAAtPoint X hX E hE y).val.app (op ⊤) ≫
        ((Scheme.Modules.pullbackId y.base).inv.app (O.pullback x).obj).val.app (op ⊤) ≫
        (O.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) := by
  intro F F_et hF hF_et x O
  have hid :
      ((Scheme.Modules.pullbackId x.base).inv.app (F.pullback x).obj).val.app (op ⊤) ≫
        (F.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) = 𝟙 _ := by
    exact stackFiniteLocallyFree_ofTrans_identity_slice
      (fun z => E.pullback z ⊞ O.pullback z)
      (fun f => finiteLocallyFree_pullbackBiprodIso f.base (E.pullback _) (O.pullback _) ≪≫
        biprod.mapIso (stackFiniteLocallyFree_trans E f) (stackFiniteLocallyFree_trans O f))
      (stackFiniteLocallyFree_biprod_trans_id E O)
      (fun f g => stackFiniteLocallyFree_biprod_trans_comp E O f g) x
  have hcoord :
      (projectiveCompletionCoordA X hX E hE).val.app (op y) =
        stackTautologicalInclusionApp X hX F hF (op y) ≫
          (stackFiniteLocallyFree_biprod_snd E O).val.app (op x) := by
    rw [projectiveCompletionCoordA, SheafOfModules.comp_val, PresheafOfModules.comp_app,
      stackFiniteLocallyFree_pullbackMap_val]
    rfl
  have hresult :
      stackTautologicalInclusionApp X hX F hF (op y) ≫
          (stackFiniteLocallyFree_biprod_snd E O).val.app (op x) =
      (projectiveCompletionCoordAAtPoint X hX E hE y).val.app (op ⊤) ≫
        ((Scheme.Modules.pullbackId y.base).inv.app (O.pullback x).obj).val.app (op ⊤) ≫
        (O.pullbackIso x).inv.app (op (Over.mk (𝟙 x))) := by
    have hs :
        (projectiveCompletionCoordAAtPoint X hX E hE y).val.app (op ⊤) =
          (tautologicalInclAtPoint X hX F hF y).val.app (op ⊤) ≫
            (biprod.snd : F.pullback x ⟶ O.pullback x).hom.val.app (op ⊤) := by
      apply ModuleCat.hom_ext
      ext t
      exact Scheme.Modules.Hom.comp_val_app_apply
        (tautologicalInclAtPoint X hX F hF y)
        (biprod.snd : F.pullback x ⟶ O.pullback x).hom ⊤ t
    rw [hs, stackFiniteLocallyFree_biprod_snd_app]
    change ((tautologicalInclAtPoint X hX F hF y).val.app (op ⊤) ≫
        ((Scheme.Modules.pullbackId x.base).inv.app (F.pullback x).obj).val.app (op ⊤) ≫
        (F.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) ≫ _ = _
    simp only [← Category.assoc, hid]
    apply ModuleCat.hom_ext
    ext t
    rfl
  exact hcoord.trans hresult

end HodgeAtoms.Stack
