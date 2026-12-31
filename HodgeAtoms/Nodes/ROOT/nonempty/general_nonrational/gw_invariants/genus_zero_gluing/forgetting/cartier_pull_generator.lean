module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- A basis of one section pulls back to a basis, without flatness. -/
theorem forgettingCartier_pull_generator {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
    (s : (sectionPairPresheaf f V hX hY).obj (op W))
    (m : M.val.obj (op V))
    (hm : Function.Bijective (fun r : globalFunctions V.V.obj => chartRingSection X V r • m)) :
    Function.Bijective (fun r : globalFunctions W.V.obj =>
      chartRingSection Y W r • etaleSectionPullbackPub f hX hY M V W s m) := by
  let P := ((etalePullback hX hY f).obj M).val.obj (op W)
  let ρ : globalFunctions W.V.obj →+*
      (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op W) :=
    ((toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor)).app (op W)).hom
  let : Module (globalFunctions W.V.obj) P := Module.compHom P ρ
  have act (r : globalFunctions W.V.obj) (x : P) : chartRingSection Y W r • x = r • x := by
    rw [chartRingSection_eq]
    rfl
  let t : M.val.obj (op V) → P := etaleSectionPullbackPub f hX hY M V W s
  have ts (r : globalFunctions V.V.obj) (x : M.val.obj (op V)) :
      t (chartRingSection X V r • x) = globalFunctionsMap s.1.hom r • t x :=
    (etaleSectionPullbackPub_smul f hX hY M V W s r x).trans (act _ _)
  let e := Equiv.ofBijective _ hm
  have ea (x y : M.val.obj (op V)) : e.symm (x + y) = e.symm x + e.symm y := by
    apply e.injective
    rw [e.apply_symm_apply, ← e.apply_symm_apply x, ← e.apply_symm_apply y]
    simp only [Equiv.symm_apply_apply]
    change chartRingSection X V _ • m + chartRingSection X V _ • m =
      chartRingSection X V (_ + _) • m
    simp only [chartRingSection_eq, map_add, add_smul]
  have es (r : globalFunctions V.V.obj) (x : M.val.obj (op V)) :
      e.symm (chartRingSection X V r • x) = r * e.symm x := by
    apply e.injective
    rw [e.apply_symm_apply, ← e.apply_symm_apply x, e.symm_apply_apply]
    change chartRingSection X V r • (chartRingSection X V _ • m) =
      chartRingSection X V (r * _) • m
    simp only [chartRingSection_eq, map_mul, mul_smul]
  let g := fun x => globalFunctionsMap s.1.hom (e.symm x)
  obtain ⟨L, ⟨ha, hs, hl⟩, -⟩ := etaleSectionPullback_existsUnique f hX hY M hM V hV W hW s
    (globalFunctions W.V.obj) g (fun x y => by simp only [g, ea, map_add])
      (fun r x => by simp only [g, es, map_mul, smul_eq_mul])
  have htm : L (t m) = 1 := by
    have h1 : e 1 = m := by
      change chartRingSection X V 1 • m = m
      rw [chartRingSection_eq, map_one, one_smul]
    exact (hl m).trans ((congrArg (globalFunctionsMap s.1.hom)
      (e.symm_apply_eq.mpr h1.symm)).trans (map_one _))
  have hi (r : globalFunctions W.V.obj) : L (chartRingSection Y W r • t m) = r := by
    rw [hs, htm, smul_eq_mul, mul_one]
  have hu := etaleSectionPullback_existsUnique f hX hY M hM V hV W hW s P t
    (etaleSectionPullbackPub_add f hX hY M V W s) ts
  have he : (fun z : P => L z • t m) = id := by
    apply hu.unique
    · refine ⟨fun x y => by rw [ha, add_smul], fun r z => by rw [hs, smul_eq_mul, mul_smul], ?_⟩
      intro x
      obtain ⟨r, rfl⟩ := e.surjective x
      change L (t (e r)) • t m = t (chartRingSection X V r • m)
      rw [ts, show L (t (e r)) = g (e r) from hl _]
      simp only [g, Equiv.symm_apply_apply]
    · exact ⟨fun _ _ => rfl, act, fun _ => rfl⟩
  exact ⟨Function.LeftInverse.injective hi, fun z => ⟨L z, (act _ _).trans (congrFun he z)⟩⟩

end HodgeAtoms.Stack
