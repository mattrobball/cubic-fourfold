module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Stalk
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
import Mathlib.LinearAlgebra.TensorProduct.Lift

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms

/-- The section over the preimage of `V` of a module `M` isomorphic to the pullback of `G`,
defined by a section of `G` over `V`. -/
noncomputable def pullbackSection {Z X : Scheme.{0}} (f : Z ⟶ X) (G : X.Modules) {M : Z.Modules}
    (e : (Scheme.Modules.pullback f).obj G ≅ M) (V : X.Opens) (s : Γ(G, V)) :
    Γ(M, f ⁻¹ᵁ V) :=
  Scheme.Modules.Hom.app e.hom (f ⁻¹ᵁ V)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).val.app (op V) s)

/-- The pullback of a restricted section has the same germ. -/
theorem germ_pullbackSection_res {Z X : Scheme.{0}} (f : Z ⟶ X) (G : X.Modules) {M : Z.Modules}
    (e : (Scheme.Modules.pullback f).obj G ≅ M) {V W : X.Opens} (h : W ≤ V) (s : Γ(G, V)) (z : Z)
    (hz : z ∈ f ⁻¹ᵁ W) :
    M.presheaf.germ (f ⁻¹ᵁ W) z hz (pullbackSection f G e W (G.presheaf.map (homOfLE h).op s)) =
      M.presheaf.germ (f ⁻¹ᵁ V) z (h hz) (pullbackSection f G e V s) := by
  let j : f ⁻¹ᵁ W ⟶ f ⁻¹ᵁ V := homOfLE fun _ hy => h hy
  have h1 : pullbackSection f G e W (G.presheaf.map (homOfLE h).op s) =
      M.presheaf.map j.op (pullbackSection f G e V s) := by
    have hu := PresheafOfModules.naturality_apply
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).val (homOfLE h).op s
    refine (congrArg (Scheme.Modules.Hom.app e.hom (f ⁻¹ᵁ W)) hu).trans ?_
    exact PresheafOfModules.naturality_apply e.hom.val j.op _
  rw [h1]
  exact TopCat.Presheaf.germ_res_apply M.presheaf j z hz _

/-- If the map of local rings at `z` is onto, every germ at `z` of the pullback of `G` is the germ
of the pullback of one local section of `G`. -/
theorem exists_germ_pullbackSection_eq {Z X : Scheme.{0}} (f : Z ⟶ X) (G : X.Modules)
    {M : Z.Modules} (e : (Scheme.Modules.pullback f).obj G ≅ M) (z : Z)
    (hf : Function.Surjective (f.stalkMap z)) (m : M.presheaf.stalk z) :
    ∃ (V : X.Opens) (hz : z ∈ f ⁻¹ᵁ V) (s : Γ(G, V)),
      M.presheaf.germ (f ⁻¹ᵁ V) z hz (pullbackSection f G e V s) = m := by
  letI : Algebra (X.presheaf.stalk (f.base z)) (Z.presheaf.stalk z) :=
    (f.stalkMap z).hom.toAlgebra
  let E := Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv f G z
  have htmul : ∀ t : Z.presheaf.stalk z ⊗[X.presheaf.stalk (f.base z)]
      (TopCat.Presheaf.stalk (C := Ab.{0}) G.val.presheaf (f.base z)),
      ∃ g, (1 : Z.presheaf.stalk z) ⊗ₜ[X.presheaf.stalk (f.base z)] g = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | tmul b g =>
      obtain ⟨a, rfl⟩ := hf b
      refine ⟨a • g, ?_⟩
      refine (TensorProduct.smul_tmul a (1 : Z.presheaf.stalk z) g).symm.trans ?_
      refine congrArg (fun b => b ⊗ₜ[X.presheaf.stalk (f.base z)] g) ?_
      exact (Algebra.smul_def a (1 : Z.presheaf.stalk z)).trans (mul_one _)
    | add x y hx hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨g', rfl⟩ := hy
      exact ⟨g + g', TensorProduct.tmul_add _ _ _⟩
  obtain ⟨g, hg⟩ := htmul (E (e.inv.stalkₗ z m))
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := Ab.{0}) G.val.presheaf g
  refine ⟨V, hV, s, ?_⟩
  have h1 := Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv_symm_one_tmul f G z V hV s
  have h2 := (Scheme.Modules.Hom.stalkₗ_germ e.hom (f ⁻¹ᵁ V) z hV
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).val.app (op V) s)).symm
  refine h2.trans ?_
  have h3 : E.symm (E (e.inv.stalkₗ z m)) = e.inv.stalkₗ z m := E.symm_apply_apply _
  rw [← hg] at h3
  refine (congrArg (e.hom.stalkₗ z) (h1.symm.trans h3)).trans ?_
  refine (LinearMap.congr_fun (Scheme.Modules.Hom.stalkₗ_comp e.inv e.hom z) m).symm.trans ?_
  rw [e.inv_hom_id, Scheme.Modules.Hom.stalkₗ_id]
  rfl

/-- An additive functional on the stalk of `G`, semilinear along a ring map `χ` from the local
ring of `Z`, extends to a functional on the stalk of the pullback. -/
theorem exists_functional_of_pullback {Z X : Scheme.{0}} (f : Z ⟶ X) (G : X.Modules)
    {M : Z.Modules} (e : (Scheme.Modules.pullback f).obj G ≅ M) (z : Z)
    {K : Type} [CommRing K] (χ : Z.presheaf.stalk z →+* K)
    (δ : G.presheaf.stalk (f z) →+ K)
    (hδ : ∀ (a : X.presheaf.stalk (f z)) g, δ (a • g) = χ (f.stalkMap z a) * δ g) :
    ∃ δ' : M.presheaf.stalk z →+ K, (∀ (b : Z.presheaf.stalk z) m, δ' (b • m) = χ b * δ' m) ∧
      ∀ (V : X.Opens) (hz : z ∈ f ⁻¹ᵁ V) (s : Γ(G, V)),
        δ' (M.presheaf.germ (f ⁻¹ᵁ V) z hz (pullbackSection f G e V s)) =
          δ (G.presheaf.germ V (f z) hz s) := by
  letI : Algebra (X.presheaf.stalk (f.base z)) (Z.presheaf.stalk z) :=
    (f.stalkMap z).hom.toAlgebra
  letI : Algebra (Z.presheaf.stalk z) K := χ.toAlgebra
  letI : Algebra (X.presheaf.stalk (f.base z)) K := (χ.comp (f.stalkMap z).hom).toAlgebra
  haveI : IsScalarTower (X.presheaf.stalk (f.base z)) (Z.presheaf.stalk z) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let E := Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv f G z
  let δₗ : (TopCat.Presheaf.stalk (C := Ab.{0}) G.val.presheaf (f.base z))
      →ₗ[X.presheaf.stalk (f.base z)] K :=
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun a g => hδ a g }
  let L := δₗ.liftBaseChange (Z.presheaf.stalk z)
  refine ⟨((L.comp E.toLinearMap).comp (e.inv.stalkₗ z)).toAddMonoidHom,
    fun b m => ((L.comp E.toLinearMap).comp (e.inv.stalkₗ z)).map_smul b m, ?_⟩
  intro V hz s
  have h1 : e.inv.stalkₗ z (M.presheaf.germ (f ⁻¹ᵁ V) z hz (pullbackSection f G e V s)) =
      ((Scheme.Modules.pullback f).obj G).presheaf.germ (f ⁻¹ᵁ V) z hz
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).val.app (op V) s) := by
    refine (congrArg (e.inv.stalkₗ z) (Scheme.Modules.Hom.stalkₗ_germ e.hom (f ⁻¹ᵁ V) z hz
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).val.app
        (op V) s)).symm).trans ?_
    refine (LinearMap.congr_fun (Scheme.Modules.Hom.stalkₗ_comp e.hom e.inv z) _).symm.trans ?_
    rw [e.hom_inv_id, Scheme.Modules.Hom.stalkₗ_id]
    rfl
  change L (E (e.inv.stalkₗ z _)) = _
  rw [h1]
  refine (congrArg L (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv_germ
    f G z V hz s)).trans ?_
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

end HodgeAtoms
