module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)

theorem nodalSchemeSlice_linear {R S : Type*} [Ring R] [Ring S]
    {A B : ModuleCat.{u} R} {C D : ModuleCat.{u} S}
    (p : A → C) (q : B → D) (f : C ⟶ D)
    (hq : Function.Bijective q)
    (ep : ∀ x y, p (x + y) = p x + p y)
    (eq : ∀ x y, q (x + y) = q x + q y)
    (hs : ∀ r : R, ∃ s : S, (∀ x, p (r • x) = s • p x) ∧
      (∀ y, q (r • y) = s • q y)) :
    ∃ t : A ⟶ B, ∀ x, f.hom (p x) = q (t.hom x) := by
  let e := Equiv.ofBijective q hq
  let t := fun x => e.symm (f.hom (p x))
  have ht : ∀ x, q (t x) = f.hom (p x) := fun x => e.apply_symm_apply _
  have ha : ∀ x y, t (x+y) = t x + t y := by
    intro x y
    apply hq.injective
    rw [eq, ht, ht, ht, ep, map_add]
  have hm : ∀ (r : R) x, t (r • x) = r • t x := by
    intro r x
    obtain ⟨s, h, k⟩ := hs r
    apply hq.injective
    rw [k, ht, ht, h, map_smul]
  exact ⟨ModuleCat.ofHom (show A →ₗ[R] B from ⟨⟨t, ha⟩, hm⟩), fun x => (ht x).symm⟩

theorem nodalSchemeSlice_smul {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : Site(X)) (d : NodalSchemeSliceData hX V) (Z : Over V)
    (N : Mod[ofAlgSpace V.V]) (g : globalFunctions Z.left.V.obj) :
    let M := (letI := sliceForget_isContinuous hX V
      SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX V) d.φ).obj N
    ∀ x : M.val.obj (op Z),
      ((show ((ringCatSheaf (Oet[X])).over V).obj.obj (op Z) from chartRingSection X Z.left g) • x : M.val.obj (op Z)) =
      (chartRingSection (ofAlgSpace V.V) ((sliceForgetFunctor hX V).obj Z) g •
        (show N.val.obj (op ((sliceForgetFunctor hX V).obj Z)) from x)) := by
  intro M x
  let y : N.val.obj (op ((sliceForgetFunctor hX V).obj Z)) := x
  have h : (d.φ.hom.app (op Z)).hom (chartRingSection X Z.left g) =
      chartRingSection (ofAlgSpace V.V) ((sliceForgetFunctor hX V).obj Z) g := by
    erw [chartRingSection_eq, chartRingSection_eq]
    exact d.functions Z g
  exact congrArg (fun r : (ringCatSheaf (Oet[ofAlgSpace V.V])).obj.obj
    (op ((sliceForgetFunctor hX V).obj Z)) => r • y) h

end HodgeAtoms
