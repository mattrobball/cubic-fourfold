module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.normalized_lci_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_det_iso_base_change_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.determinant_map_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_term_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.PullbackChartRefine
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Affine
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public section
open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory TensorProduct
namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

open Scheme.Modules
open scoped ChangeOfRings
universe u

local notation "via[" f ", " g ", " E ", " a ", " b "]" =>
  NatTrans.app (Iso.inv (pullbackComp f g)) E ≫ CategoryTheory.Functor.map (pullback f) a ≫ b

local notation "specBC[" A ", " B "]" => Spec.map (CommRingCat.ofHom (algebraMap A B))
local notation "tildeBC[" A ", " B "]" =>
  TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap A B))
local notation "extIso[" B ", " M "]" => ModuleCat.extendScalarsAlgebraMapIso (S := B) M
local notation "tildeMap[" B ", " v "]" => CategoryTheory.Functor.mapIso (tilde.functor (CommRingCat.of B)) v
local notation "affTerm[" A ", " B ", " s ", " E ", " M ", " a ", " x "]" =>
  (Iso.app (Iso.symm (pullbackComp specBC[A, B] s)) E ≪≫
    CategoryTheory.Functor.mapIso (pullback specBC[A, B]) a ≪≫
    Iso.app tildeBC[A, B] M ≪≫ tildeMap[B, extIso[B, M]]) ≪≫ tildeMap[B, x]

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_term_square
    {Y Y' : Scheme.{u}} (k : Y' ⟶ Y)
    {K K' L L' : Type u} [CommRing K] [CommRing K'] [CommRing L] [CommRing L']
    [Algebra K K'] [Algebra L L'] [Algebra K L] [Algebra K' L']
    (hKL : ∀ a : K, algebraMap L L' (algebraMap K L a) = algebraMap K' L' (algebraMap K K' a))
    (s : Spec (CommRingCat.of K) ⟶ Y) (s' : Spec (CommRingCat.of K') ⟶ Y')
    (hs : s' ≫ k = specBC[K, K'] ≫ s)
    (hsq : (specBC[K', L'] ≫ s') ≫ k = specBC[L, L'] ≫ (specBC[K, L] ≫ s))
    {M : ModuleCat.{u} K} {M' : ModuleCat.{u} K'} {Z : ModuleCat.{u} L} {Z' : ModuleCat.{u} L'}
    (u : ModuleCat.of K' (K' ⊗[K] M) ≅ M')
    (τ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] M)) ≅ ModuleCat.of L' (L' ⊗[L] (L ⊗[K] M)))
    (hτ : ∀ m : M, τ.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    (x : ModuleCat.of L (L ⊗[K] M) ≅ Z) (x' : ModuleCat.of L' (L' ⊗[K'] M') ≅ Z')
    {E : Y.Modules} {E' : Y'.Modules} (e : (pullback k).obj E ≅ E')
    (a : (pullback s).obj E ≅ tilde M) (a' : (pullback s').obj E' ≅ tilde M')
    (ha : ((pullback s').mapIso e ≪≫ a').hom =
      ((pullbackComp s' k).app E ≪≫ (pullbackCongr hs).app E ≪≫
        (pullbackComp specBC[K, K'] s).symm.app E ≪≫ (pullback specBC[K, K']).mapIso a ≪≫
        (tildeBC[K, K']).app M ≪≫ tildeMap[K', extIso[K', M]]).hom ≫
        (tilde.functor (.of K')).map u.hom) :
    let w := (x.toLinearEquiv.baseChange L L' _ _).toModuleIso.symm ≪≫ τ.symm ≪≫
      (u.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫ x'
    via[(specBC[K', L'] ≫ s'), k, E, e.hom, (affTerm[K', L', s', E', M', a', x']).hom] =
      (pullbackCongr hsq).hom.app E ≫
        via[specBC[L, L'], (specBC[K, L] ≫ s), E, (affTerm[K, L, s, E, M, a, x]).hom,
          ((tildeBC[L, L']).app Z ≪≫ tildeMap[L', (extIso[L', Z] ≪≫ w)]).hom] := by
  intro w
  let b := (pullbackComp s' k).symm.app E ≪≫ (pullback s').mapIso e ≪≫ a'
  have hb : b = ((pullbackCongr hs).app E ≪≫
      (pullbackComp specBC[K, K'] s).symm.app E ≪≫ (pullback specBC[K, K']).mapIso a ≪≫
      (tildeBC[K, K']).app M ≪≫ tildeMap[K', extIso[K', M]]) ≪≫ tildeMap[K', u] := by
    apply Iso.ext
    rw [show b.hom = (pullbackComp s' k).inv.app E ≫ ((pullback s').mapIso e ≪≫ a').hom from rfl, ha]
    simp only [Iso.trans_hom, Iso.app_hom, Category.assoc, Functor.mapIso_hom]
    exact Iso.inv_hom_id_app_assoc (pullbackComp s' k) E _
  have hh : specBC[L, L'] ≫ specBC[K, L] = specBC[K', L'] ≫ specBC[K, K'] := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hKL))
  have h1 := hsq.symm.trans (Category.assoc specBC[K', L'] s' k)
  have fac := congrArg Iso.hom
    (affineTildePullbackTerm_factor_square s (s' ≫ k) hs.symm a b u hb x x' hh h1 τ hτ)
  have nat : (pullback (specBC[K', L'] ≫ s')).map e.hom ≫
      (pullbackComp specBC[K', L'] s').inv.app E' =
      (pullbackComp specBC[K', L'] s').inv.app ((pullback k).obj E) ≫
        (pullback specBC[K', L']).map ((pullback s').map e.hom) :=
    (pullbackComp specBC[K', L'] s').inv.naturality e.hom
  apply (cancel_epi ((pullbackCongr (Category.assoc specBC[K', L'] s' k)).inv.app E)).mp
  simp only [b, w, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc] at fac ⊢
  let P := pullback specBC[K', L']
  erw [P.map_comp_assoc ((pullbackComp s' k).inv.app E) ((pullback s').map e.hom ≫ a'.hom),
       P.map_comp_assoc ((pullback s').map e.hom) a'.hom] at fac
  erw [reassoc_of% nat, reassoc_of% Stacks.AlgebraicGeometry.Scheme.Modules.pullbackComp_assoc_inv_app
    specBC[K', L'] s' k E, fac]
  simp only [pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_trans_assoc]
  rfl

local notation "wedgeMap[" f ", " W ", " n ", " E ", " a "]" =>
  NatTrans.app (pullbackExteriorPowerComparison f n) E ≫
    CategoryTheory.Functor.map (SheafOfModules.exteriorPower (Scheme.sheaf W) n) a
local notation "epIso[" f ", " rr ", " n ", " E ", " mm ", " a "]" =>
  asIso (NatTrans.app (pullbackExteriorPowerComparison f n) E) ≪≫
    CategoryTheory.Functor.mapIso (SheafOfModules.exteriorPower (Scheme.sheaf (Spec (CommRingCat.of rr))) n) a ≪≫
      Iso.symm (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of rr) n mm)
local notation "bcWedge[" A ", " B ", " M ", " n ", " w "]" =>
  exteriorPower.baseChangeEquiv A M B n ≪≫ₗ LinearEquiv.exteriorPower (CategoryTheory.Iso.toLinearEquiv w) n
local notation "sheafBC[" A ", " B ", " M ", " v "]" =>
  Iso.app tildeBC[A, B] M ≪≫ tildeMap[B, (extIso[B, M] ≪≫ v)]

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_wedge_bc {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (M : ModuleCat.{u} A) (N : ModuleCat.{u} B)
    (w : ModuleCat.of B (B ⊗[A] M) ≅ N) :
    (wedgeMap[specBC[A, B], Spec (CommRingCat.of B), n, tilde M,
      (sheafBC[A, B, M, w]).hom]) ≫ (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of B) n N).inv =
    (pullback specBC[A, B]).map (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) n M).inv ≫
      (sheafBC[A, B, M.exteriorPower n, (bcWedge[A, B, M, n, w]).toModuleIso]).hom := by
  let v := extIso[B, M] ≪≫ w
  have hv : ModuleCat.exteriorPower.map v.hom n =
      (v.toLinearEquiv.exteriorPower n).toModuleIso.hom := by
    rw [LinearEquiv.toModuleIso_hom, LinearEquiv.exteriorPower_toLinearMap]
    rfl
  have hmod : extIso[B, M.exteriorPower n] ≪≫ (bcWedge[A, B, M, n, w]).toModuleIso =
      TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M ≪≫
        (v.toLinearEquiv.exteriorPower n).toModuleIso := by
    have h : v.toLinearEquiv = (extIso[B, M]).toLinearEquiv.trans w.toLinearEquiv :=
      LinearEquiv.ext fun _ => rfl
    rw [h, LinearEquiv.exteriorPower_trans]
    exact congrArg (fun i => i ≪≫ (w.toLinearEquiv.exteriorPower n).toModuleIso)
      (extendScalarsAlgebraMapIso_exteriorPower (B := B) n M)
  rw [hmod]
  apply (cancel_epi ((pullback specBC[A, B]).map
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) n M).hom)).mp
  let P := pullback specBC[A, B]
  let T := tilde.functor (CommRingCat.of B)
  let F := SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n
  let h₀ := ((tildeBC[A, B]).app M).hom
  let cc := (pullbackExteriorPowerComparison specBC[A, B] n).app (tilde M)
  erw [Iso.hom_inv_id_map_assoc (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso
    (R := CommRingCat.of A) n M) P, Category.assoc cc (F.map (h₀ ≫ T.map v.hom)),
    F.map_comp_assoc h₀ (T.map v.hom)]
  have slide {U V W X Y Z R S : (Spec (CommRingCat.of B)).Modules}
      (p : U ⟶ V) (c : V ⟶ W) (d : W ⟶ X) (t : X ⟶ Y) (i : Z ≅ X) (j : R ≅ Y)
      (b : U ⟶ S) (u : S ⟶ Z) (v : Z ⟶ R)
      (h : p ≫ c ≫ d = b ≫ u ≫ i.hom) (h' : t ≫ j.inv = i.inv ≫ v) :
      p ≫ c ≫ d ≫ t ≫ j.inv = b ≫ u ≫ v := by
    rw [reassoc_of% h, h', Iso.hom_inv_id_assoc]
  have nat := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_inv_naturality
    (R := CommRingCat.of B) n v.hom
  rw [hv] at nat
  let α := TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M
  let β := (v.toLinearEquiv.exteriorPower n).toModuleIso
  have join {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
      (T : C ⥤ D) {U : D} {W X Y : C} (b : U ⟶ T.obj W) (α : W ≅ X) (β : X ≅ Y) :
      b ≫ T.map α.hom ≫ T.map β.hom = b ≫ (T.mapIso (α ≪≫ β)).hom := by
    rw [Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp]
  refine Eq.trans ?_ (join T ((tildeBC[A, B]).app (M.exteriorPower n)).hom α β)
  exact slide (P.map (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso
      (R := CommRingCat.of A) n M).hom) cc (F.map h₀) (F.map (T.map v.hom))
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of B)
      n ((ModuleCat.extendScalars (algebraMap A B)).obj M))
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of B) n N)
    ((tildeBC[A, B]).app (M.exteriorPower n)).hom
    (T.map (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom)
    (T.map (v.toLinearEquiv.exteriorPower n).toModuleIso.hom)
    (TauCeti.AlgebraicGeometry.pullback_tildeExteriorPowerIso_hom
      (CommRingCat.ofHom (algebraMap A B)) n M) nat

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_wedge_square
    {Y Y' : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {k : Y' ⟶ Y} {s : Spec (CommRingCat.of A) ⟶ Y} {s' : Spec (CommRingCat.of B) ⟶ Y'}
    [Flat s] [Flat s'] (h : s' ≫ k = specBC[A, B] ≫ s)
    {E : Y.Modules} {E' : Y'.Modules} [E.IsQuasicoherent] [E'.IsQuasicoherent]
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} B}
    (e : (pullback k).obj E ≅ E') (a : (pullback s).obj E ≅ tilde M)
    (b : (pullback s').obj E' ≅ tilde N) (w : ModuleCat.of B (B ⊗[A] M) ≅ N)
    (ha : via[s', k, E, e.hom, b.hom] = (pullbackCongr h).hom.app E ≫
      via[specBC[A, B], s, E, a.hom, (sheafBC[A, B, M, w]).hom]) (n : ℕ) :
    let D := (SheafOfModules.exteriorPower Y.sheaf n).obj E
    via[s', k, D, (wedgeMap[k, Y', n, E, e.hom]), (epIso[s', B, n, E', N, b]).hom] =
      (pullbackCongr h).hom.app D ≫ via[specBC[A, B], s, D, (epIso[s, A, n, E, M, a]).hom,
        (sheafBC[A, B, M.exteriorPower n, (bcWedge[A, B, M, n, w]).toModuleIso]).hom] := by
  intro D
  have tr {p q : Spec (CommRingCat.of B) ⟶ Y} (hp : p = q)
      (z : (pullback q).obj E ⟶ tilde N) :
      (wedgeMap[p, Spec (CommRingCat.of B), n, E, ((pullbackCongr hp).hom.app E ≫ z)]) =
        (pullbackCongr hp).hom.app D ≫ (wedgeMap[q, Spec (CommRingCat.of B), n, E, z]) := by
    subst q
    change (pullbackExteriorPowerComparison p n).app E ≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
          (𝟙 ((pullback p).obj E) ≫ z) = 𝟙 ((pullback p).obj D) ≫ _
    erw [Category.id_comp z, Category.id_comp ((pullbackExteriorPowerComparison p n).app E ≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map z)]
  have lhs := paste_exterior_maps s' k e.hom b.hom (rfl : n = n) rfl
  have rhs := paste_exterior_maps specBC[A, B] s a.hom (sheafBC[A, B, M, w]).hom (rfl : n = n) rfl
  simp only [eqToHom_refl, Category.comp_id] at lhs rhs
  have core := lhs.trans ((congrArg (fun z => (wedgeMap[(s' ≫ k), Spec (CommRingCat.of B), n, E, z]))
    ha).trans ((tr h _).trans (congrArg ((pullbackCongr h).hom.app D ≫ ·) rhs.symm)))
  have finish {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] (P : C ⥤ D)
      {J K L L₁ : C} {X Y Z U V W R : D}
      (p : X ⟶ Y) (q : Y ⟶ Z) (c : Z ⟶ U) (d : U ⟶ V)
      (x : X ⟶ W) (y : W ⟶ P.obj J) (a : J ⟶ K) (b : K ⟶ L)
      (z : P.obj L ⟶ V) (i : L ⟶ L₁) (j : V ⟶ R) (w : P.obj L₁ ⟶ R)
      (h : p ≫ q ≫ c ≫ d = x ≫ y ≫ P.map (a ≫ b) ≫ z)
      (h' : z ≫ j = P.map i ≫ w) :
      p ≫ q ≫ c ≫ d ≫ j = x ≫ y ≫ P.map (a ≫ b ≫ i) ≫ w := by
    rw [reassoc_of% h, h']
    simp only [P.map_comp, Category.assoc]
  exact finish (pullback specBC[A, B]) ((pullbackComp s' k).inv.app D)
    ((pullback s').map (wedgeMap[k, Y', n, E, e.hom]))
    ((pullbackExteriorPowerComparison s' n).app E')
    ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map b.hom)
    ((pullbackCongr h).hom.app D) ((pullbackComp specBC[A, B] s).inv.app D)
    ((pullbackExteriorPowerComparison s n).app E)
    ((SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map a.hom)
    (wedgeMap[specBC[A, B], Spec (CommRingCat.of B), n, tilde M, (sheafBC[A, B, M, w]).hom])
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) n M).inv
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of B) n N).inv
    (sheafBC[A, B, M.exteriorPower n, (bcWedge[A, B, M, n, w]).toModuleIso]).hom core
    (normalized_wedge_bc n M N w)

local notation "dualOf[" f ", " X ", " Y ", " N ", " a "]" =>
  NatTrans.app (CategoryTheory.Functor.ihomComparison (pullback f) N) (𝟙_ (Scheme.Modules Y)) ≫
    CategoryTheory.Functor.map (ihom (CategoryTheory.Functor.obj (pullback f) N)) (Iso.hom (pullbackObjUnitIso f)) ≫
      NatTrans.app (MonoidalClosed.pre (Iso.inv a)) (𝟙_ (Scheme.Modules X))

local notation "tensorOf[" f ", " D ", " N ", " a ", " b "]" =>
  Functor.OplaxMonoidal.δ (pullback f) D N ≫ (a ⊗ₘ b)

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_dual_square {X Y Z T : Scheme.{u}}
    {f : X ⟶ Y} {g : Y ⟶ T} {r : X ⟶ Z} {s : Z ⟶ T}
    (h : f ≫ g = r ≫ s) {A : T.Modules} {B : Y.Modules} {C : Z.Modules} {D : X.Modules}
    (a : (pullback g).obj A ≅ B) (b : (pullback f).obj B ≅ D)
    (c : (pullback s).obj A ≅ C) (d : (pullback r).obj C ≅ D)
    (hs : via[f, g, A, a.hom, b.hom] = (pullbackCongr h).hom.app A ≫ via[r, s, A, c.hom, d.hom]) :
    via[f, g, (ihom A).obj (𝟙_ T.Modules), (dualOf[g, Y, T, A, a]), (dualOf[f, X, Y, B, b])] =
    (pullbackCongr h).hom.app ((ihom A).obj (𝟙_ T.Modules)) ≫
      via[r, s, (ihom A).obj (𝟙_ T.Modules), (dualOf[s, Z, T, A, c]), (dualOf[r, X, Z, C, d])] := by
  let m := (pullbackComp r s).symm.app A ≪≫ (pullback r).mapIso c ≪≫ d
  have tr {p q : X ⟶ T} (hp : p = q) (i : (pullback q).obj A ≅ D) :
      (dualOf[p, X, T, A, ((pullbackCongr hp).app A ≪≫ i)]) =
        (pullbackCongr hp).hom.app ((ihom A).obj (𝟙_ T.Modules)) ≫ (dualOf[q, X, T, A, i]) := by
    subst q
    simp [pullbackCongr]
  exact (paste_dual_maps f g a b ((pullbackCongr h).app A ≪≫ m) hs).trans
    ((tr h m).trans (congrArg ((pullbackCongr h).hom.app ((ihom A).obj (𝟙_ T.Modules)) ≫ ·)
      (paste_dual_maps r s c d m rfl).symm))

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_tensor_square {X Y Z T : Scheme.{u}}
    {f : X ⟶ Y} {g : Y ⟶ T} {r : X ⟶ Z} {s : Z ⟶ T}
    (h : f ≫ g = r ≫ s) {A U : T.Modules} {B V : Y.Modules} {C W : Z.Modules} {D P : X.Modules}
    (a : (pullback g).obj A ⟶ B) (b : (pullback f).obj B ⟶ D)
    (c : (pullback s).obj A ⟶ C) (d : (pullback r).obj C ⟶ D)
    (i : (pullback g).obj U ⟶ V) (j : (pullback f).obj V ⟶ P)
    (l : (pullback s).obj U ⟶ W) (m : (pullback r).obj W ⟶ P)
    (ha : via[f, g, A, a, b] = (pullbackCongr h).hom.app A ≫ via[r, s, A, c, d])
    (hi : via[f, g, U, i, j] = (pullbackCongr h).hom.app U ≫ via[r, s, U, l, m]) :
    via[f, g, (A ⊗ U), (tensorOf[g, A, U, a, i]), (tensorOf[f, B, V, b, j])] =
    (pullbackCongr h).hom.app (A ⊗ U) ≫
      via[r, s, (A ⊗ U), (tensorOf[s, A, U, c, l]), (tensorOf[r, C, W, d, m])] := by
  have tr {p q : X ⟶ T} (hp : p = q) (x : (pullback q).obj A ⟶ D)
      (y : (pullback q).obj U ⟶ P) :
      (tensorOf[p, A, U, ((pullbackCongr hp).hom.app A ≫ x), ((pullbackCongr hp).hom.app U ≫ y)]) =
        (pullbackCongr hp).hom.app (A ⊗ U) ≫ (tensorOf[q, A, U, x, y]) := by
    subst q
    simp [pullbackCongr]
  exact (paste_tensor_maps f g a i b j _ _ ha hi).trans ((tr h _ _).trans
    (congrArg ((pullbackCongr h).hom.app (A ⊗ U) ≫ ·)
      (paste_tensor_maps r s c l d m _ _ rfl rfl).symm))

local notation "muT[" R ", " X ", " Y "]" =>
  @Functor.Monoidal.μIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of R))
    TauCeti.AlgebraicGeometry.tildeMonoidal X Y

open MonoidalCategory in
set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_tensor_bc {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X Y : ModuleCat.{u} A) (N V : ModuleCat.{u} B)
    (f : (B ⊗[A] X) ≃ₗ[B] N) (g : (B ⊗[A] Y) ≃ₗ[B] V) :
    (tensorOf[specBC[A, B], tilde X, tilde Y, (sheafBC[A, B, X, f.toModuleIso]).hom,
      (sheafBC[A, B, Y, g.toModuleIso]).hom]) ≫ (muT[B, N, V]).hom =
    (pullback specBC[A, B]).map (muT[A, X, Y]).hom ≫
      (sheafBC[A, B, (X ⊗ Y), (TensorProduct.AlgebraTensorModule.distribBaseChange A B X Y ≪≫ₗ
        TensorProduct.congr f g).toModuleIso]).hom := by
  let _ : (tilde.functor (CommRingCat.of B)).Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  let v := extIso[B, X] ≪≫ f.toModuleIso
  let w := extIso[B, Y] ≪≫ g.toModuleIso
  have h := congrArg Iso.hom (tildeCompPullbackIso_μ_pullback (B := B) X Y)
  rw [tensorBaseChange_factors X Y (N := N) (V := V) f g]
  have glue {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
      [MonoidalCategory C] [MonoidalCategory D] (T : C ⥤ D) [T.Monoidal]
      {L K U V : D} {X Y X' Y' Z : C}
      (p : L ⟶ K) (q : K ⟶ T.obj Z) (δ : L ⟶ U ⊗ V)
      (e : U ⟶ T.obj X) (e' : V ⟶ T.obj Y) (m : X ⊗ Y ≅ Z) (v : X ⟶ X') (w : Y ⟶ Y')
      (h : p ≫ q = δ ≫ (e ⊗ₘ e') ≫ (Functor.Monoidal.μIso T X Y).hom ≫ T.map m.hom) :
      (δ ≫ ((e ≫ T.map v) ⊗ₘ (e' ≫ T.map w))) ≫ (Functor.Monoidal.μIso T X' Y').hom =
        p ≫ q ≫ T.map (m.inv ≫ (v ⊗ₘ w)) := by
    rw [← Category.assoc p, h]
    simp only [Category.assoc, ← T.map_comp, Iso.hom_inv_id_assoc, Functor.Monoidal.μIso_hom]
    rw [← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
  exact glue (tilde.functor (CommRingCat.of B)) ((pullback specBC[A, B]).map (muT[A, X, Y]).hom)
    ((tildeBC[A, B]).app (X ⊗ Y)).hom
    (Functor.OplaxMonoidal.δ (pullback specBC[A, B]) (tilde X) (tilde Y))
    ((tildeBC[A, B]).app X).hom ((tildeBC[A, B]).app Y).hom
    (Functor.Monoidal.μIso (ModuleCat.extendScalars (algebraMap A B)) X Y) v.hom w.hom h

local notation "dualMod[" R ", " M "]" => ModuleCat.of R (Module.Dual R M)
local notation "dualT[" rr ", " mm "]" =>
  CategoryTheory.Functor.mapIso (ihom (tilde (R := CommRingCat.of rr) mm))
    (@Functor.Monoidal.εIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of rr))
      TauCeti.AlgebraicGeometry.tildeMonoidal) ≪≫
    Iso.app (Iso.symm (TauCeti.AlgebraicGeometry.tildeIhomIso (R := CommRingCat.of rr) mm))
      (𝟙_ (ModuleCat (CommRingCat.of rr))) ≪≫
    tildeMap[rr, LinearEquiv.toModuleIso (ModuleCat.homLinearEquiv (R := rr) (S := rr) (M := mm)
      (N := 𝟙_ (ModuleCat (CommRingCat.of rr))))]
local notation "finishT[" rr ", " X ", " Y "]" =>
  MonoidalCategory.tensorIso (Iso.refl (tilde (R := CommRingCat.of rr) X)) (dualT[rr, Y]) ≪≫
    muT[rr, X, dualMod[rr, Y]]
local notation "dualBC[" aa ", " bb ", " Y ", " g "]" =>
  Stacks.TwoTermComplex.homBaseChangeEquiv bb Y aa ≪≫ₗ
    LinearEquiv.arrowCongr (LinearEquiv.refl bb (bb ⊗[aa] Y))
      (Iso.toLinearEquiv (lidEquivBC (A := aa) (B := bb))) ≪≫ₗ
    LinearEquiv.arrowCongr g (LinearEquiv.refl bb bb)

open MonoidalCategory in
set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_det_bc {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X Y : ModuleCat.{u} (CommRingCat.of A)) (N V : ModuleCat.{u} (CommRingCat.of B))
    [Module.Finite A Y] [Module.Projective A Y] [Module.FinitePresentation A Y]
    [Module.FinitePresentation B V]
    (f : (B ⊗[A] X) ≃ₗ[B] N) (g : (B ⊗[A] Y) ≃ₗ[B] V) :
    let y : (pullback specBC[A, B]).obj (tilde (R := CommRingCat.of A) Y) ≅
        tilde (R := CommRingCat.of B) V := sheafBC[A, B, Y, g.toModuleIso]
    let z : (pullback specBC[A, B]).obj ((ihom (tilde Y)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules)) ⟶
        (ihom (tilde V)).obj (𝟙_ (Spec (CommRingCat.of B)).Modules) :=
      ((pullback specBC[A, B]).ihomComparison (tilde Y)).app (𝟙_ (Spec (CommRingCat.of A)).Modules) ≫
        (ihom ((pullback specBC[A, B]).obj (tilde Y))).map (pullbackObjUnitIso specBC[A, B]).hom ≫
        ((MonoidalClosed.internalHom.mapIso y.symm.op).app (𝟙_ (Spec (CommRingCat.of B)).Modules)).hom
    (tensorOf[specBC[A, B], tilde X, (ihom (tilde Y)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules),
      (sheafBC[A, B, X, f.toModuleIso]).hom,
      z]) ≫ (finishT[B, N, V]).hom =
    (pullback specBC[A, B]).map (finishT[A, X, Y]).hom ≫
      (sheafBC[A, B, (X ⊗ dualMod[A, Y]),
        (TensorProduct.AlgebraTensorModule.distribBaseChange A B X (Module.Dual A Y) ≪≫ₗ
          TensorProduct.congr f (dualBC[A, B, Y, g])).toModuleIso]).hom := by
  intro y z
  let v := extIso[B, Y] ≪≫ g.toModuleIso
  have he : ((extIso[B, Y]).symm ≪≫ v).toLinearEquiv = g := by
    have hv : (extIso[B, Y]).symm ≪≫ v = g.toModuleIso := by
      apply Iso.ext
      exact Iso.inv_hom_id_assoc (extIso[B, Y]) g.toModuleIso.hom
    rw [hv]
    rfl
  have hd := dualFactor_pullback_hom Y V v
  erw [he] at hd
  have hd' :
      z ≫ (dualT[B, V]).hom =
        (pullback specBC[A, B]).map (dualT[A, Y]).hom ≫
          (sheafBC[A, B, dualMod[A, Y], (dualBC[A, B, Y, g]).toModuleIso]).hom := by
    dsimp only [z]
    rw [Category.assoc, Category.assoc]
    exact hd
  have ht := normalized_tensor_bc X (dualMod[A, Y]) N (dualMod[B, V]) f (dualBC[A, B, Y, g])
  have combine {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
      [MonoidalCategory C] [MonoidalCategory D] (P : C ⥤ D) [P.OplaxMonoidal]
      {X Y V Z : C} {L M N R : D}
      (a : P.obj X ⟶ L) (b : P.obj Y ⟶ M) (c : Y ⟶ V) (d : M ⟶ N) (e : P.obj V ⟶ N)
      (i : X ⊗ V ⟶ Z) (j : L ⊗ N ⟶ R) (w : P.obj Z ⟶ R)
      (hd : b ≫ d = P.map c ≫ e)
      (ht : (Functor.OplaxMonoidal.δ P X V ≫ (a ⊗ₘ e)) ≫ j = P.map i ≫ w) :
      (Functor.OplaxMonoidal.δ P X Y ≫ (a ⊗ₘ b)) ≫ (𝟙 L ⊗ₘ d) ≫ j =
        P.map ((𝟙 X ⊗ₘ c) ≫ i) ≫ w := by
    rw [P.map_comp_assoc, ← ht, Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, hd, ← Functor.OplaxMonoidal.δ_natural_assoc, P.map_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  exact combine (pullback specBC[A, B]) (sheafBC[A, B, X, f.toModuleIso]).hom z
    (dualT[A, Y]).hom (dualT[B, V]).hom
    (sheafBC[A, B, dualMod[A, Y], (dualBC[A, B, Y, g]).toModuleIso]).hom
    (muT[A, X, dualMod[A, Y]]).hom (muT[B, N, dualMod[B, V]]).hom _ hd' ht

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_linear_det
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X : CochainComplex (ModuleCat.{u} A) ℤ} {n m : ℕ}
    (hX : HasTwoTermProjectiveRanks X n m)
    {N V : ModuleCat.{u} B}
    (f : ModuleCat.of B (B ⊗[A] X.X 0) ≅ N)
    (g : ModuleCat.of B (B ⊗[A] X.X (-1)) ≅ V) :
    letI := hX.finite₁
    letI := hX.projective₁
    affineTwoTermDetSpaceBaseChange hX (hasTwoTermProjectiveRanks_extendScalars (B := B) hX) ≪≫ₗ
      TensorProduct.congr ((extIso[B, X.X 0] ≪≫ f).toLinearEquiv.exteriorPower n)
        (((extIso[B, X.X (-1)] ≪≫ g).toLinearEquiv.exteriorPower m).symm.dualMap) =
    TensorProduct.AlgebraTensorModule.distribBaseChange A B (⋀[A]^n (X.X 0))
        (Module.Dual A (⋀[A]^m (X.X (-1)))) ≪≫ₗ
      TensorProduct.congr (bcWedge[A, B, X.X 0, n, f])
        (dualBC[A, B, (⋀[A]^m (X.X (-1))), (bcWedge[A, B, X.X (-1), m, g])]) := by
  let _ := hX.finite₁
  let _ := hX.projective₁
  have hf : (extIso[B, X.X 0] ≪≫ f).toLinearEquiv =
      (extIso[B, X.X 0]).toLinearEquiv.trans f.toLinearEquiv := LinearEquiv.ext fun _ => rfl
  have hg : (extIso[B, X.X (-1)] ≪≫ g).toLinearEquiv =
      (extIso[B, X.X (-1)]).toLinearEquiv.trans g.toLinearEquiv := LinearEquiv.ext fun _ => rfl
  rw [hf, hg, LinearEquiv.exteriorPower_trans, LinearEquiv.exteriorPower_trans,
    LinearEquiv.trans_symm, ← LinearEquiv.dualMap_trans, TensorProduct.congr_trans,
    ← LinearEquiv.trans_assoc, affineTwoTermDetSpaceBaseChange_comp_extendScalarsIso,
    LinearEquiv.trans_assoc, ← TensorProduct.congr_trans]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_identification_square
    {X Y Z T : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ T} {r : X ⟶ Z} {s : Z ⟶ T}
    (h : f ≫ g = r ≫ s)
    {L A : T.Modules} {L' B : Y.Modules} {C M : Z.Modules} {D N : X.Modules}
    (i : L ≅ A) (j : L' ≅ B) (θ : (pullback g).obj L ≅ L')
    (a : (pullback g).obj A ⟶ B) (b : (pullback f).obj B ⟶ D)
    (c : (pullback s).obj A ⟶ C) (d : (pullback r).obj C ⟶ D)
    (u : C ⟶ M) (v : D ⟶ N) (w : (pullback r).obj M ⟶ N)
    (ha : (pullback g).map i.inv ≫ θ.hom ≫ j.hom = a)
    (hs : via[f, g, A, a, b] = (pullbackCongr h).hom.app A ≫ via[r, s, A, c, d])
    (hd : d ≫ v = (pullback r).map u ≫ w) :
    (pullback f).map θ.hom ≫ (pullback f).map j.hom ≫ b ≫ v =
      (pullbackComp f g).hom.app L ≫ (pullbackCongr h).hom.app L ≫
        (pullbackComp r s).inv.app L ≫ (pullback r).map ((pullback s).map i.hom ≫ c ≫ u) ≫ w := by
  have hi : θ.hom ≫ j.hom = (pullback g).map i.hom ≫ a := by
    rw [← ha, Iso.hom_inv_id_map_assoc]
  have nat₁ : (pullbackComp f g).inv.app L ≫ (pullback f).map ((pullback g).map i.hom) =
      (pullback (f ≫ g)).map i.hom ≫ (pullbackComp f g).inv.app A :=
    ((pullbackComp f g).inv.naturality i.hom).symm
  have nat₂ : (pullback (r ≫ s)).map i.hom ≫ (pullbackComp r s).inv.app A =
      (pullbackComp r s).inv.app L ≫ (pullback r).map ((pullback s).map i.hom) :=
    (pullbackComp r s).inv.naturality i.hom
  apply (cancel_epi ((pullbackComp f g).inv.app L)).mp
  rw [Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, hi, Functor.map_comp_assoc,
    reassoc_of% nat₁, reassoc_of% hs, (pullbackCongr h).hom.naturality_assoc,
    reassoc_of% nat₂, hd, Functor.map_comp_assoc, Functor.map_comp_assoc]

local notation "detOver[" R ", " M ", " P ", " n "]" =>
  ModuleCat.of R ((⋀[R]^n M) ⊗[R] Module.Dual R (⋀[R]^(n - 1) P))
local notation "detMap[" k ", " Y ", " Z ", " D ", " N ", " a ", " b "]" =>
  tensorOf[k, D, CategoryTheory.Functor.obj (ihom N) (𝟙_ (Scheme.Modules Y)), a, (dualOf[k, Z, Y, N, b])]
local notation "detAff[" R ", " s ", " Y ", " D ", " N ", " M ", " P ", " a ", " b ", " i "]" =>
  CategoryTheory.Functor.map (pullback s) (Iso.hom i) ≫
    (detMap[s, Y, Spec (CommRingCat.of R), D, N, (Iso.hom a), b]) ≫ Iso.hom (finishT[R, M, P])

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_tilde_factors
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X : CochainComplex (ModuleCat.{u} A) ℤ} {M P : ModuleCat.{u} B}
    {n : ℕ} (hX : HasTwoTermProjectiveRanks X n (n - 1))
    (w : ModuleCat.of B (B ⊗[A] X.X 0) ≅ M) (v : ModuleCat.of B (B ⊗[A] X.X (-1)) ≅ P) :
    letI := hX.finite₁
    letI := hX.projective₁
    let U := (X.X 0).exteriorPower n
    let V := (X.X (-1)).exteriorPower (n - 1)
    letI : Module.Projective A V := exteriorPower.instProjective _
    letI : Module.Finite A V := exteriorPower.instFinite
    let U' := M.exteriorPower n
    let V' := P.exteriorPower (n - 1)
    let f : (B ⊗[A] U) ≃ₗ[B] U' := bcWedge[A, B, X.X 0, n, w]
    let g : (B ⊗[A] V) ≃ₗ[B] V' := bcWedge[A, B, X.X (-1), (n - 1), v]
    let bc := affineTwoTermDetSpaceBaseChange hX (hasTwoTermProjectiveRanks_extendScalars (B := B) hX)
    let dw : ((⋀[B]^n (((cochainComplexExtendScalars A B).obj X).X 0)) ⊗[B]
          Module.Dual B (⋀[B]^(n - 1) (((cochainComplexExtendScalars A B).obj X).X (-1)))) ≃ₗ[B]
          ((⋀[B]^n M) ⊗[B] Module.Dual B (⋀[B]^(n - 1) P)) :=
      TensorProduct.congr ((extIso[B, X.X 0] ≪≫ w).toLinearEquiv.exteriorPower n)
        (((extIso[B, X.X (-1)] ≪≫ v).toLinearEquiv.exteriorPower (n - 1)).symm.dualMap) ≪≫ₗ
      (eqToIso (congrArg (fun j => detOver[B, M, P, j]) (rfl : n = n))).toLinearEquiv
    let dWIso := @LinearEquiv.toModuleIso B _
      ((⋀[B]^n (((cochainComplexExtendScalars A B).obj X).X 0)) ⊗[B]
        Module.Dual B (⋀[B]^(n - 1) (((cochainComplexExtendScalars A B).obj X).X (-1))))
      ((⋀[B]^n M) ⊗[B] Module.Dual B (⋀[B]^(n - 1) P)) inferInstance inferInstance inferInstance inferInstance dw
    (sheafBC[A, B, (U ⊗ dualMod[A, V]),
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B U (Module.Dual A V) ≪≫ₗ
        TensorProduct.congr f (dualBC[A, B, V, g])).toModuleIso]).hom =
      (sheafBC[A, B, (U ⊗ dualMod[A, V]), bc.toModuleIso]).hom ≫
        (tildeMap[B, dWIso]).hom := by
  let _ := hX.finite₁
  let _ := hX.projective₁
  intro U V U' V' f g bc dw dWIso
  let _ : Module.Projective A V := exteriorPower.instProjective _
  let _ : Module.Finite A V := exteriorPower.instFinite
  have hlin : bc ≪≫ₗ dw =
      TensorProduct.AlgebraTensorModule.distribBaseChange A B U (Module.Dual A V) ≪≫ₗ
        TensorProduct.congr f (dualBC[A, B, V, g]) := by
    exact normalized_linear_det hX w v
  have hm : extIso[B, (U ⊗ dualMod[A, V])] ≪≫
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B U (Module.Dual A V) ≪≫ₗ
        TensorProduct.congr f (dualBC[A, B, V, g])).toModuleIso =
      (extIso[B, (U ⊗ dualMod[A, V])] ≪≫ bc.toModuleIso) ≪≫ dWIso := by
    rw [← hlin]
    rfl
  rw [hm]
  have join {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] (T : C ⥤ D)
      {V : D} {X Y Z : C} (b : V ≅ T.obj X) (a : X ≅ Y) (d : Y ≅ Z) :
      (b ≪≫ T.mapIso (a ≪≫ d)).hom =
        (b ≪≫ T.mapIso a).hom ≫ (T.mapIso d).hom := by
    rw [Iso.trans_hom, Iso.trans_hom b, Functor.mapIso_hom, Iso.trans_hom,
      Functor.map_comp, Category.assoc, Functor.mapIso_hom, Functor.mapIso_hom]
  let T := tilde.functor (CommRingCat.of B)
  let Δ := U ⊗ dualMod[A, V]
  let X₁ := (cochainComplexExtendScalars A B).obj X
  let Δ₁ := detOver[B, X₁.X 0, X₁.X (-1), n]
  let Δ₂ := detOver[B, M, P, n]
  let η : (pullback specBC[A, B]).obj (tilde (R := CommRingCat.of A) Δ) ≅
      T.obj ((ModuleCat.extendScalars (algebraMap A B)).obj Δ) := (tildeBC[A, B]).app Δ
  let α : (ModuleCat.extendScalars (algebraMap A B)).obj Δ ≅ Δ₁ := extIso[B, Δ] ≪≫ bc.toModuleIso
  exact join T (X := (ModuleCat.extendScalars (algebraMap A B)).obj Δ) (Y := Δ₁) (Z := Δ₂) η α dWIso

set_option backward.isDefEq.respectTransparency.types false in
private theorem normalized_det_assembly
    {Y Z : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {k : Z ⟶ Y} {s : Spec (CommRingCat.of A) ⟶ Y} {t : Spec (CommRingCat.of B) ⟶ Z}
    [Flat s] [Flat t] (h : t ≫ k = specBC[A, B] ≫ s)
    {E F : Y.Modules} {G H : Z.Modules}
    [E.IsQuasicoherent] [F.IsQuasicoherent] [G.IsQuasicoherent] [H.IsQuasicoherent]
    (e : (pullback k).obj E ≅ G) (l : (pullback k).obj F ≅ H)
    {X : CochainComplex (ModuleCat.{u} A) ℤ} {M P : ModuleCat.{u} B}
    {n m : ℕ} (hn : n = m) (hX : HasTwoTermProjectiveRanks X n (n - 1))
    [Module.FinitePresentation A ((X.X (-1)).exteriorPower (n - 1))]
    [Module.FinitePresentation B (P.exteriorPower (m - 1))]
    (a : (pullback s).obj E ≅ tilde (X.X 0)) (b : (pullback s).obj F ≅ tilde (X.X (-1)))
    (c : (pullback t).obj G ≅ tilde M) (d : (pullback t).obj H ≅ tilde P)
    (w : ModuleCat.of B (B ⊗[A] X.X 0) ≅ M) (v : ModuleCat.of B (B ⊗[A] X.X (-1)) ≅ P)
    (hw : via[t, k, E, e.hom, c.hom] = (pullbackCongr h).hom.app E ≫
      via[specBC[A, B], s, E, a.hom, (sheafBC[A, B, X.X 0, w]).hom])
    (hv : via[t, k, F, l.hom, d.hom] = (pullbackCongr h).hom.app F ≫
      via[specBC[A, B], s, F, b.hom, (sheafBC[A, B, X.X (-1), v]).hom])
    (hiso : IsIso ((pullbackExteriorPowerComparison k (n - 1)).app F))
    {L : Y.Modules} {L' : Z.Modules} (θ : (pullback k).obj L ≅ L') :
    let D := (SheafOfModules.exteriorPower Y.sheaf n).obj E
    let N := (SheafOfModules.exteriorPower Y.sheaf (n - 1)).obj F
    let D' := (SheafOfModules.exteriorPower Z.sheaf m).obj G
    let N' := (SheafOfModules.exteriorPower Z.sheaf (m - 1)).obj H
    let p : (pullback k).obj D ⟶ D' := (pullbackExteriorPowerComparison k n).app E ≫
      (SheafOfModules.exteriorPower Z.sheaf n).map e.hom ≫
      eqToHom (congrArg (fun j => (SheafOfModules.exteriorPower Z.sheaf j).obj G) hn)
    let q : (pullback k).obj N ≅ N' :=
      @asIso _ _ _ _ _ hiso ≪≫ (SheafOfModules.exteriorPower Z.sheaf (n - 1)).mapIso l ≪≫
        eqToIso (congrArg (fun j => (SheafOfModules.exteriorPower Z.sheaf (j - 1)).obj H) hn)
    let bc := affineTwoTermDetSpaceBaseChange hX (hasTwoTermProjectiveRanks_extendScalars (B := B) hX)
    let dw : ((⋀[B]^n (((cochainComplexExtendScalars A B).obj X).X 0)) ⊗[B]
          Module.Dual B (⋀[B]^(n - 1) (((cochainComplexExtendScalars A B).obj X).X (-1)))) ≃ₗ[B]
          ((⋀[B]^m M) ⊗[B] Module.Dual B (⋀[B]^(m - 1) P)) :=
      TensorProduct.congr ((extIso[B, X.X 0] ≪≫ w).toLinearEquiv.exteriorPower n)
        (((extIso[B, X.X (-1)] ≪≫ v).toLinearEquiv.exteriorPower (n - 1)).symm.dualMap) ≪≫ₗ
      (eqToIso (congrArg (fun j => detOver[B, M, P, j]) hn)).toLinearEquiv
    let dWIso := @LinearEquiv.toModuleIso B _
      ((⋀[B]^n (((cochainComplexExtendScalars A B).obj X).X 0)) ⊗[B]
        Module.Dual B (⋀[B]^(n - 1) (((cochainComplexExtendScalars A B).obj X).X (-1))))
      ((⋀[B]^m M) ⊗[B] Module.Dual B (⋀[B]^(m - 1) P)) inferInstance inferInstance inferInstance inferInstance dw
    ∀ (i : L ≅ D ⊗ (ihom N).obj (𝟙_ Y.Modules)) (j : L' ≅ D' ⊗ (ihom N').obj (𝟙_ Z.Modules)),
      (pullback k).map i.inv ≫ θ.hom ≫ j.hom = (detMap[k, Y, Z, D, N, p, q]) →
      (pullback t).map θ.hom ≫ (detAff[B, t, Z, D', N', M.exteriorPower m, P.exteriorPower (m - 1),
        (epIso[t, B, m, G, M, c]), (epIso[t, B, (m - 1), H, P, d]), j]) =
      (pullbackComp t k).hom.app L ≫ (pullbackCongr h).hom.app L ≫
        (pullbackComp specBC[A, B] s).inv.app L ≫
        (pullback specBC[A, B]).map (detAff[A, s, Y, D, N, (X.X 0).exteriorPower n,
          (X.X (-1)).exteriorPower (n - 1), (epIso[s, A, n, E, X.X 0, a]),
          (epIso[s, A, (n - 1), F, X.X (-1), b]), i]) ≫
        (sheafBC[A, B, detOver[A, X.X 0, X.X (-1), n], bc.toModuleIso]).hom ≫
        (tildeMap[B, dWIso]).hom := by
  subst m
  intro D N D' N' p q bc dw dWIso i j hθ
  let U := (X.X 0).exteriorPower n
  let V := (X.X (-1)).exteriorPower (n - 1)
  let U' := M.exteriorPower n
  let V' := P.exteriorPower (n - 1)
  let f : (B ⊗[A] U) ≃ₗ[B] U' := bcWedge[A, B, X.X 0, n, w]
  let g : (B ⊗[A] V) ≃ₗ[B] V' := bcWedge[A, B, X.X (-1), (n - 1), v]
  let a₀ := epIso[s, A, n, E, X.X 0, a]
  let a₁ := epIso[s, A, (n - 1), F, X.X (-1), b]
  let b₀ := epIso[t, B, n, G, M, c]
  let b₁ := epIso[t, B, (n - 1), H, P, d]
  let u₀ := sheafBC[A, B, U, f.toModuleIso]
  let u₁ := sheafBC[A, B, V, g.toModuleIso]
  have h₀ : via[t, k, D, p, b₀.hom] = (pullbackCongr h).hom.app D ≫
      via[specBC[A, B], s, D, a₀.hom, u₀.hom] := by
    dsimp only [p, eqToHom_refl]
    rw [Category.comp_id]
    exact normalized_wedge_square h e a c w hw n
  have h₁ : via[t, k, N, q.hom, b₁.hom] = (pullbackCongr h).hom.app N ≫
      via[specBC[A, B], s, N, a₁.hom, u₁.hom] := by
    simp only [q, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, eqToIso.hom, eqToHom_refl,
      Category.comp_id]
    exact normalized_wedge_square h l b d v hv (n - 1)
  have hd := normalized_dual_square h q b₁ a₁ u₁ h₁
  have ht := normalized_tensor_square h p b₀.hom a₀.hom u₀.hom _ _ _ _ h₀ hd
  let _ := hX.finite₁
  let _ := hX.projective₁
  let _ : Module.Projective A V := exteriorPower.instProjective _
  let _ : Module.Finite A V := exteriorPower.instFinite
  refine normalized_identification_square h i j θ _ _ _ _ (finishT[A, U, V]).hom
    (finishT[B, U', V']).hom _ hθ ht ?_
  refine (normalized_det_bc U V U' V' f g).trans ?_
  exact congrArg ((pullback specBC[A, B]).map (finishT[A, U, V]).hom ≫ ·)
    (normalized_tilde_factors hX w v)

set_option backward.isDefEq.respectTransparency.types false in
/-- The affine determinant identification for one chart intertwines a normalized
comparison with scalar extension and the determinant of the two term maps. -/
@[blueprint "normalized_affine_det_square"]
theorem normalized_affine_det_square
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
    (A : LCICurveChart f) (A' : LCICurveChart f')
    (k : A'.W ⟶ A.W) (hd : A.d = A'.d)
    (θ : (Scheme.Modules.pullback k).obj Line[A] ≅ Line[A'])
    {K K' L L' : Type u} [CommRing K] [CommRing K'] [CommRing L] [CommRing L']
    [Algebra K K'] [Algebra L L'] [Algebra K L] [Algebra K' L']
    [Algebra.Etale K L] [Algebra.Etale K' L']
    (hKL : ∀ a : K, algebraMap L L' (algebraMap K L a) = algebraMap K' L' (algebraMap K K' a))
    (s : Spec (CommRingCat.of K) ⟶ A.W) (s' : Spec (CommRingCat.of K') ⟶ A'.W)
    [IsOpenImmersion s] [IsOpenImmersion s']
    (hs : s' ≫ k = Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ s)
    (hsq : (Spec.map (CommRingCat.ofHom (algebraMap K' L')) ≫ s') ≫ k =
      Spec.map (CommRingCat.ofHom (algebraMap L L')) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ s))
    {M₀ M₁ : ModuleCat.{u} K} {M₀' M₁' : ModuleCat.{u} K'}
    (u₀ : ModuleCat.of K' (K' ⊗[K] M₀) ≅ M₀') (u₁ : ModuleCat.of K' (K' ⊗[K] M₁) ≅ M₁')
    (τ₀ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] M₀)) ≅ ModuleCat.of L' (L' ⊗[L] (L ⊗[K] M₀)))
    (hτ₀ : ∀ m : M₀, τ₀.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    (τ₁ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] M₁)) ≅ ModuleCat.of L' (L' ⊗[L] (L ⊗[K] M₁)))
    (hτ₁ : ∀ m : M₁, τ₁.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    {X : CochainComplex (ModuleCat.{u} L) ℤ} {X' : CochainComplex (ModuleCat.{u} L') ℤ}
    (hX : HasTwoTermProjectiveRanks X A.d (A.d - 1))
    (hX' : HasTwoTermProjectiveRanks X' A'.d (A'.d - 1))
    (x₀ : ModuleCat.of L (L ⊗[K] M₀) ≅ X.X 0) (x₁ : ModuleCat.of L (L ⊗[K] M₁) ≅ X.X (-1))
    (x₀' : ModuleCat.of L' (L' ⊗[K'] M₀') ≅ X'.X 0) (x₁' : ModuleCat.of L' (L' ⊗[K'] M₁') ≅ X'.X (-1))
    (W : (cochainComplexExtendScalars L L').obj X ≅ X')
    (hW₀ : HomologicalComplex.Hom.isoApp W 0 =
      ModuleCat.extendScalarsAlgebraMapIso (S := L') (X.X 0) ≪≫
        ((x₀.toLinearEquiv.baseChange L L' _ _).toModuleIso.symm ≪≫ τ₀.symm ≪≫
          (u₀.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫ x₀'))
    (hW₁ : HomologicalComplex.Hom.isoApp W (-1) =
      ModuleCat.extendScalarsAlgebraMapIso (S := L') (X.X (-1)) ≪≫
        ((x₁.toLinearEquiv.baseChange L L' _ _).toModuleIso.symm ≪≫ τ₁.symm ≪≫
          (u₁.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫ x₁')) :
  let Ω {X Y : Scheme.{u}} (p : X ⟶ Y) : X.Modules :=
    let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      Y.sheaf X.sheaf).symm ⟨p.c⟩
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  let E₀ := (Scheme.Modules.pullback A.i).obj (Ω A.p)
  let E₁ : Scheme.Modules _ := (@Scheme.Hom.conormal _ _ A.i (@IsImmersion.instOfIsClosedImmersion _ _ _ A.regular.1)).obj
  let E₀' := (Scheme.Modules.pullback A'.i).obj (Ω A'.p)
  let E₁' : Scheme.Modules _ := (@Scheme.Hom.conormal _ _ A'.i (@IsImmersion.instOfIsClosedImmersion _ _ _ A'.regular.1)).obj
  let D := (SheafOfModules.exteriorPower A.W.sheaf A.d).obj E₀
  let N := (SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj E₁
  let D' := (SheafOfModules.exteriorPower A'.W.sheaf A'.d).obj E₀'
  let N' := (SheafOfModules.exteriorPower A'.W.sheaf (A'.d - 1)).obj E₁'
  let F := Scheme.Modules.pullback k
  let cmp := (Scheme.Modules.pullbackExteriorPowerComparison k (A.d - 1)).app E₁
  ∀ (e₀ : F.obj E₀ ≅ E₀') (e₁ : F.obj E₁ ≅ E₁') (hn : IsIso cmp)
    (hq : N.IsQuasicoherent),
    (letI := hq
     letI : Closed (C := A.W.Modules) N := MonoidalClosed.closed (C := A.W.Modules) N
     let detE₀ : F.obj D ⟶ D' :=
       (Scheme.Modules.pullbackExteriorPowerComparison k A.d).app E₀ ≫
         (SheafOfModules.exteriorPower A'.W.sheaf A.d).map e₀.hom ≫
         eqToHom (congrArg (fun n => (SheafOfModules.exteriorPower A'.W.sheaf n).obj E₀') hd)
     let detE₁ : F.obj N ≅ N' :=
       @asIso _ _ _ _ cmp hn ≪≫
         (SheafOfModules.exteriorPower A'.W.sheaf (A.d - 1)).mapIso e₁ ≪≫
         eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower A'.W.sheaf (n - 1)).obj E₁') hd)
     let dual : F.obj ((ihom N).obj (𝟙_ A.W.Modules)) ⟶ (ihom N').obj (𝟙_ A'.W.Modules) :=
       ((AlgebraicGeometry.Scheme.Modules.pullback k).ihomComparison N).app (𝟙_ A.W.Modules) ≫
         (ihom (F.obj N)).map (Scheme.Modules.pullbackObjUnitIso k).hom ≫
         ((MonoidalClosed.internalHom.mapIso detE₁.symm.op).app (𝟙_ A'.W.Modules)).hom
     F.map (eqToHom (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular
         A.conormalRank).symm) ≫ θ.hom ≫
       eqToHom (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular
         A'.conormalRank) =
       Functor.OplaxMonoidal.δ F D ((ihom N).obj (𝟙_ A.W.Modules)) ≫
       (detE₀ ⊗ₘ dual)) →
    ∀ [E₀.IsQuasicoherent] [E₁.IsQuasicoherent] [D.IsQuasicoherent] [N.IsFinitePresentation]
      [E₀'.IsQuasicoherent] [E₁'.IsQuasicoherent] [D'.IsQuasicoherent] [N'.IsFinitePresentation]
      (a₀ : (Scheme.Modules.pullback s).obj E₀ ≅ tilde M₀)
      (a₁ : (Scheme.Modules.pullback s).obj E₁ ≅ tilde M₁)
      (a₀' : (Scheme.Modules.pullback s').obj E₀' ≅ tilde M₀')
      (a₁' : (Scheme.Modules.pullback s').obj E₁' ≅ tilde M₁'),
      let ρ := Spec.map (CommRingCat.ofHom (algebraMap K K'))
      let check {E : A.W.Modules} {E' : A'.W.Modules} {M : ModuleCat.{u} K}
          {M' : ModuleCat.{u} K'}
          (t : F.obj E ≅ E')
          (α : (Scheme.Modules.pullback s).obj E ≅ tilde M)
          (β : (Scheme.Modules.pullback s').obj E' ≅ tilde M')
          (m : ModuleCat.of K' (K' ⊗[K] M) ≅ M') : Prop :=
        ((Scheme.Modules.pullback s').mapIso t ≪≫ β).hom =
          ((Scheme.Modules.pullbackComp s' k).app E ≪≫
            (Scheme.Modules.pullbackCongr hs).app E ≪≫
            ((Scheme.Modules.pullbackComp ρ s).app E).symm ≪≫
            (Scheme.Modules.pullback ρ).mapIso α ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap K K'))).app M ≪≫
            (tilde.functor (.of K')).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := K') M)).hom ≫
          (tilde.functor (.of K')).map m.hom
      check e₀ a₀ a₀' u₀ → check e₁ a₁ a₁' u₁ →
      let r := Spec.map (CommRingCat.ofHom (algebraMap K L))
      let r' := Spec.map (CommRingCat.ofHom (algebraMap K' L'))
      let t := Spec.map (CommRingCat.ofHom (algebraMap L L'))
      letI : Flat r := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
      letI : Flat r' := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
      letI := A.smooth
      letI := A'.smooth
      letI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
      letI : Smooth A'.p := SmoothOfRelativeDimension.smooth A'.d A'.p
      letI := hX.finite₁
      letI := hX.projective₁
      letI := hX'.finite₁
      letI := hX'.projective₁
      letI : Module.FinitePresentation L ((X.X (-1)).exteriorPower (A.d - 1)) :=
        @Module.finitePresentation_of_projective L _ _ _ _ (exteriorPower.instProjective _)
          exteriorPower.instFinite
      letI : Module.FinitePresentation L' ((X'.X (-1)).exteriorPower (A'.d - 1)) :=
        @Module.finitePresentation_of_projective L' _ _ _ _ (exteriorPower.instProjective _)
          exteriorPower.instFinite
      let term {J H : Type u} [CommRing J] [CommRing H] [Algebra J H] {Y : Scheme.{u}}
          (v : Spec (CommRingCat.of J) ⟶ Y) {E : Y.Modules} {M : ModuleCat.{u} J}
          (a : (Scheme.Modules.pullback v).obj E ≅ tilde M)
          {Z : ModuleCat.{u} H} (x : ModuleCat.of H (H ⊗[J] M) ≅ Z) :=
        let p := Spec.map (CommRingCat.ofHom (algebraMap J H))
        (((Scheme.Modules.pullbackComp p v).symm.app E) ≪≫
          (Scheme.Modules.pullback p).mapIso a ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap J H))).app M ≪≫
          (tilde.functor (.of H)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := H) M)) ≪≫
          (tilde.functor (.of H)).mapIso x
      let α := affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
        (r ≫ s) (X.X 0) (X.X (-1)) (term s a₀ x₀) (term s a₁ x₁)
      let α' := affineLocalDeterminantTildeIso A'.p A'.i A'.d A'.regular A'.positive A'.conormalRank
        (r' ≫ s') (X'.X 0) (X'.X (-1)) (term s' a₀' x₀') (term s' a₁' x₁')
      let Δ := ModuleCat.of L ((⋀[L]^A.d (X.X 0)) ⊗[L] Module.Dual L (⋀[L]^(A.d - 1) (X.X (-1))))
      let bc := affineTwoTermDetSpaceBaseChange hX (hasTwoTermProjectiveRanks_extendScalars (B := L') hX)
      let dw : ((⋀[L']^A.d (((cochainComplexExtendScalars L L').obj X).X 0)) ⊗[L']
          Module.Dual L' (⋀[L']^(A.d - 1) (((cochainComplexExtendScalars L L').obj X).X (-1)))) ≃ₗ[L']
          ((⋀[L']^A'.d (X'.X 0)) ⊗[L'] Module.Dual L' (⋀[L']^(A'.d - 1) (X'.X (-1)))) :=
         (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower A.d)
        (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower (A.d - 1)).symm.dualMap) ≪≫ₗ
      (eqToIso (congrArg (fun n => ModuleCat.of L'
        ((⋀[L']^n (X'.X 0)) ⊗[L'] Module.Dual L' (⋀[L']^(n - 1) (X'.X (-1))))) hd)).toLinearEquiv)
      let bcIso := @LinearEquiv.toModuleIso L' _
        (L' ⊗[L] ((⋀[L]^A.d (X.X 0)) ⊗[L] Module.Dual L (⋀[L]^(A.d - 1) (X.X (-1)))))
        ((⋀[L']^A.d (((cochainComplexExtendScalars L L').obj X).X 0)) ⊗[L']
          Module.Dual L' (⋀[L']^(A.d - 1) (((cochainComplexExtendScalars L L').obj X).X (-1)))) inferInstance inferInstance inferInstance inferInstance bc
      let dWIso := @LinearEquiv.toModuleIso L' _
        ((⋀[L']^A.d (((cochainComplexExtendScalars L L').obj X).X 0)) ⊗[L']
          Module.Dual L' (⋀[L']^(A.d - 1) (((cochainComplexExtendScalars L L').obj X).X (-1))))
          ((⋀[L']^A'.d (X'.X 0)) ⊗[L'] Module.Dual L' (⋀[L']^(A'.d - 1) (X'.X (-1)))) inferInstance inferInstance inferInstance inferInstance dw
      ((Scheme.Modules.pullback (r' ≫ s')).mapIso θ ≪≫ α').hom =
        ((Scheme.Modules.pullbackComp (r' ≫ s') k).app Line[A]).hom ≫
        ((Scheme.Modules.pullbackCongr hsq).app Line[A]).hom ≫
        ((Scheme.Modules.pullbackComp t (r ≫ s)).app Line[A]).inv ≫
        (Scheme.Modules.pullback t).map α.hom ≫
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap L L'))).app Δ ≪≫
          (tilde.functor (.of L')).mapIso
            (ModuleCat.extendScalarsAlgebraMapIso (S := L') Δ ≪≫ bcIso)).hom ≫
        ((tilde.functor (.of L')).mapIso dWIso).hom := by
  intro Ω E₀ E₁ E₀' E₁' D N D' N' F cmp e₀ e₁ hn hq hθ
    _ _ _ _ _ _ _ _ a₀ a₁ a₀' a₁' ρ check ha₀ ha₁ r r' t
    term α α' Δ bc dw bcIso dWIso
  let _ : Flat r := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let _ : Flat r' := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let _ := A.smooth
  let _ := A'.smooth
  let _ : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
  let _ : Smooth A'.p := SmoothOfRelativeDimension.smooth A'.d A'.p
  let _ := hX.finite₁
  let _ := hX.projective₁
  let _ := hX'.finite₁
  let _ := hX'.projective₁
  let _ : Module.FinitePresentation L ((X.X (-1)).exteriorPower (A.d - 1)) :=
    @Module.finitePresentation_of_projective L _ _ _ _ (exteriorPower.instProjective _) exteriorPower.instFinite
  let _ : Module.FinitePresentation L' ((X'.X (-1)).exteriorPower (A'.d - 1)) :=
    @Module.finitePresentation_of_projective L' _ _ _ _ (exteriorPower.instProjective _) exteriorPower.instFinite
  let w₀ := (x₀.toLinearEquiv.baseChange L L' _ _).toModuleIso.symm ≪≫ τ₀.symm ≪≫
    (u₀.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫ x₀'
  let w₁ := (x₁.toLinearEquiv.baseChange L L' _ _).toModuleIso.symm ≪≫ τ₁.symm ≪≫
    (u₁.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫ x₁'
  have ht₀ := normalized_term_square k hKL s s' hs hsq u₀ τ₀ hτ₀ x₀ x₀' e₀ a₀ a₀' ha₀
  have ht₁ := normalized_term_square k hKL s s' hs hsq u₁ τ₁ hτ₁ x₁ x₁' e₁ a₁ a₁' ha₁
  let i : Line[A] ≅ D ⊗ (ihom N).obj (𝟙_ A.W.Modules) :=
    eqToIso (localDeterminantLine_eq A.p A.i A.d A.smooth A.positive A.regular A.conormalRank)
  let j : Line[A'] ≅ D' ⊗ (ihom N').obj (𝟙_ A'.W.Modules) :=
    eqToIso (localDeterminantLine_eq A'.p A'.i A'.d A'.smooth A'.positive A'.regular A'.conormalRank)
  have h := normalized_det_assembly (s := r ≫ s) (t := r' ≫ s') hsq e₀ e₁ hd hX
    (term s a₀ x₀) (term s a₁ x₁) (term s' a₀' x₀') (term s' a₁' x₁')
    w₀ w₁ ht₀ ht₁ hn θ i j hθ
  dsimp only [α, α', dWIso, dw]
  rw [hW₀, hW₁]
  erw [affineLocalDeterminantTildeIso_eq, affineLocalDeterminantTildeIso_eq,
    affineLocalDeterminantIdentification_eq, affineLocalDeterminantIdentification_eq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at h ⊢
  exact h

end HodgeAtoms
