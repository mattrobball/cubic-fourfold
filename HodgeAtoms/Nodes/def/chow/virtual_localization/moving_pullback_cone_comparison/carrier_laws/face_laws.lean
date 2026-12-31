module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.comparison_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.faithfulness.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The small étale module of a bundle on a stack. -/
local notation "et[" X ", " E "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- The map of small étale modules given by a map of bundles. -/
local notation "etMap[" X ", " A ", " B ", " f "]" =>
  (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
    (stackFiniteLocallyFree_toEtaleMap (M₀ := A) (M₁ := B) f)
/-- The pullback of a bundle along a map of stacks. -/
local notation "pb[" A ", " B ", " g ", " E "]" =>
  stackFiniteLocallyFree_pullback (Z := A) (Y := B) g E
/-- The comparison of the étale pullback of a bundle with the étale module of its pullback. -/
local notation "cmp[" Y ", " X ", " g ", " hX ", " hY ", " E "]" =>
  (show (dmModulePullback g hX hY).obj et[X, E] ⟶ et[Y, pb[Y, X, g, E]] from by
    unfold dmModulePullback
    exact stackFiniteLocallyFree_etalePullbackComparison g hX hY E)
/-- The pullback along a face of an automorphism, on the pullback along the composite. -/
local notation "face[" f ", " p ", " q ", " h ", " hF ", " hP ", " hY ", " M ", " e "]" =>
  eqToHom (congrArg (fun k => (dmModulePullback k hF hY).obj M) (Eq.symm h)) ≫
    (dmModulePullbackComp f p hY hP hF).inv.app M ≫ (dmModulePullback f hP hY).map e ≫
      (dmModulePullbackComp f p hY hP hF).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hF hY).obj M) h)

/-- The diagram chase which moves an endomorphism across the comparison of two pullbacks. -/
theorem face_diagram_chase {C : Type*} [Category* C] {a a' b b' g h k : C} {κ₁ : a ⟶ a'}
    {κ₂ : a' ⟶ a} {κ : b ⟶ b'} {i : a ⟶ b} {i' : a' ⟶ b'} {u : b ⟶ g} {v : g ⟶ h} {w : b' ⟶ k}
    {s : h ⟶ k} {s' : k ⟶ h} {t : a ⟶ a} {r : g ⟶ g} {r' : h ⟶ h} {d : k ⟶ k} {x y : a' ⟶ a'}
    (k₁ : κ₁ ≫ κ₂ = 𝟙 a) (k₂ : κ₂ ≫ κ₁ = 𝟙 a') (h₁ : κ ≫ w = u ≫ v ≫ s) (h₂ : r ≫ v = v ≫ r')
    (h₃ : i ≫ κ = κ₁ ≫ i') (h₄ : t ≫ i ≫ u = (i ≫ u) ≫ r) (h₅ : d = s' ≫ r' ≫ s)
    (h₆ : s ≫ s' = 𝟙 h) (hx : x = 𝟙 a') (hy : y = 𝟙 a') :
    (x ≫ κ₂ ≫ t ≫ κ₁ ≫ y) ≫ i' ≫ w = (i' ≫ w) ≫ d := by
  subst hx hy h₅
  have e₁ : i' ≫ w = κ₂ ≫ i ≫ u ≫ v ≫ s := by
    rw [← h₁, reassoc_of% h₃, reassoc_of% k₂]
  have e₂ : κ₁ ≫ i' ≫ w = i ≫ u ≫ v ≫ s := by
    rw [e₁, reassoc_of% k₁]
  simp only [Category.assoc] at h₄
  simp only [Category.id_comp, Category.assoc]
  rw [e₂, reassoc_of% h₄, reassoc_of% h₂, reassoc_of% e₁, reassoc_of% h₆]

/-- Maps of bundles on a Deligne–Mumford stack with the same maps of small étale modules are
equal. -/
theorem carrierMap_ext_of_etale {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (A B : StackFiniteLocallyFreeModule X) {f g : A.carrier ⟶ B.carrier}
    (h : etMap[X, A, B, f] = etMap[X, A, B, g]) : f = g := by
  apply stackFiniteLocallyFree_toEtaleMap_injective hX A B
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact congrArg (fun m => m.val.app U z) h

variable {Y P F : StackInGroupoids.{u}} (p : StackInGroupoids.Hom P F)
  (hF : IsDeligneMumford F) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
  (E : StackFiniteLocallyFreeModule F) (M : DifferentialStackModules F) (ε : et[F, E] ≅ M)
  (e : (dmModulePullback p hF hP).obj M ⟶ (dmModulePullback p hF hP).obj M)
  (c : (pb[P, F, p, E]).carrier ⟶ (pb[P, F, p, E]).carrier)
  (hc : e ≫ (dmModulePullback p hF hP).map ε.inv ≫ cmp[P, F, p, hF, hP, E] =
    ((dmModulePullback p hF hP).map ε.inv ≫ cmp[P, F, p, hF, hP, E]) ≫
      etMap[P, pb[P, F, p, E], pb[P, F, p, E], c])

include hc

/-- An automorphism of the étale pullback of a bundle which is given by a map of the big flat
pullback has, along every face, a pullback which is given by the map with the same values. -/
theorem exists_carrierMap_of_face (f : StackInGroupoids.Hom Y P) (q : StackInGroupoids.Hom Y F)
    (h : f.vcomp p = q) :
    ∃ d : (pb[Y, F, q, E]).carrier ⟶ (pb[Y, F, q, E]).carrier,
      face[f, p, q, h, hF, hP, hY, M, e] ≫
          (dmModulePullback q hF hY).map ε.inv ≫ cmp[Y, F, q, hF, hY, E] =
        ((dmModulePullback q hF hY).map ε.inv ≫ cmp[Y, F, q, hF, hY, E]) ≫
          etMap[Y, pb[Y, F, q, E], pb[Y, F, q, E], d] ∧
      ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
        HEq (d.val.app (op y))
          (c.val.app (op ((Pseudofunctor.CoGrothendieck.map f).obj y))) := by
  subst h
  let δ := stackFiniteLocallyFree_pullbackCompIso f p E
  let fc : (pb[Y, P, f, pb[P, F, p, E]]).carrier ⟶ (pb[Y, P, f, pb[P, F, p, E]]).carrier :=
    stackFiniteLocallyFree_pullbackMap f c
  refine ⟨δ.inv ≫ fc ≫ δ.hom, ?_, fun y => ?_⟩
  · have hcomp := dmBundleComparison_comp p f hF hP hY E
    have hnat := dmBundleComparison_naturality f hP hY c
    have hε := (dmModulePullbackComp f p hY hP hF).hom.naturality ε.inv
    have hf : (dmModulePullback f hP hY).map e ≫
        (dmModulePullback f hP hY).map ((dmModulePullback p hF hP).map ε.inv) ≫
          (dmModulePullback f hP hY).map cmp[P, F, p, hF, hP, E] =
        ((dmModulePullback f hP hY).map ((dmModulePullback p hF hP).map ε.inv) ≫
          (dmModulePullback f hP hY).map cmp[P, F, p, hF, hP, E]) ≫
            (dmModulePullback f hP hY).map etMap[P, pb[P, F, p, E], pb[P, F, p, E], c] := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun k => (dmModulePullback f hP hY).map k) hc
    have hsplit : etMap[Y, pb[Y, F, f.vcomp p, E], pb[Y, F, f.vcomp p, E],
        δ.inv ≫ fc ≫ δ.hom] =
        etMap[Y, pb[Y, F, f.vcomp p, E], pb[Y, P, f, pb[P, F, p, E]], δ.inv] ≫
        etMap[Y, pb[Y, P, f, pb[P, F, p, E]], pb[Y, P, f, pb[P, F, p, E]], fc] ≫
        etMap[Y, pb[Y, P, f, pb[P, F, p, E]], pb[Y, F, f.vcomp p, E], δ.hom] := by
      rw [← Functor.map_comp, ← Functor.map_comp,
        ← stackFiniteLocallyFree_toEtaleMap_comp (M₁ := pb[Y, P, f, pb[P, F, p, E]]),
        ← stackFiniteLocallyFree_toEtaleMap_comp (M₁ := pb[Y, P, f, pb[P, F, p, E]])]
    have hδ : etMap[Y, pb[Y, P, f, pb[P, F, p, E]], pb[Y, F, f.vcomp p, E], δ.hom] ≫
        etMap[Y, pb[Y, F, f.vcomp p, E], pb[Y, P, f, pb[P, F, p, E]], δ.inv] = 𝟙 _ := by
      rw [← Functor.map_comp,
        ← stackFiniteLocallyFree_toEtaleMap_comp (M₁ := pb[Y, F, f.vcomp p, E]),
        δ.hom_inv_id, stackFiniteLocallyFree_toEtaleMap_id]
      exact CategoryTheory.Functor.map_id _ _
    exact face_diagram_chase (Iso.hom_inv_id_app (dmModulePullbackComp f p hY hP hF) M)
      (Iso.inv_hom_id_app (dmModulePullbackComp f p hY hP hF) M) hcomp hnat hε hf hsplit hδ
      (eqToHom_refl _ _) (eqToHom_refl _ _)
  · refine heq_of_eq ?_
    have h₁ := stackFiniteLocallyFree_pullbackCompIso_hom_app f p E (op y)
    have h₂ : δ.hom.val.app (op y) ≫ (δ.inv ≫ fc ≫ δ.hom).val.app (op y) =
        fc.val.app (op y) ≫ δ.hom.val.app (op y) :=
      congrArg (fun k => k.val.app (op y)) (δ.hom_inv_id_assoc (fc ≫ δ.hom))
    have h₃ : fc.val.app (op y) = c.val.app (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) :=
      congrArg (fun k => k.app (op y)) (stackFiniteLocallyFree_pullbackMap_val f c)
    exact (Category.id_comp _).symm.trans ((congrArg (fun k => k ≫ _) h₁.symm).trans
      (h₂.trans ((congrArg (fun k => _ ≫ k) h₁).trans ((Category.comp_id _).trans h₃))))

/-- When three faces of an automorphism satisfy a product law on the étale pullbacks, the maps on
the big flat site satisfy it at every test. -/
theorem carrierMap_face_comp (m b r : StackInGroupoids.Hom Y P) (q : StackInGroupoids.Hom Y F)
    (hm : m.vcomp p = q) (hb : b.vcomp p = q) (hr : r.vcomp p = q)
    (law : face[m, p, q, hm, hF, hP, hY, M, e] =
      face[b, p, q, hb, hF, hP, hY, M, e] ≫ face[r, p, q, hr, hF, hP, hY, M, e]) :
    ∃ dm db dr : (pb[Y, F, q, E]).carrier ⟶ (pb[Y, F, q, E]).carrier, dm = db ≫ dr ∧
      ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
        HEq (dm.val.app (op y)) (c.val.app (op ((Pseudofunctor.CoGrothendieck.map m).obj y))) ∧
        HEq (db.val.app (op y)) (c.val.app (op ((Pseudofunctor.CoGrothendieck.map b).obj y))) ∧
        HEq (dr.val.app (op y)) (c.val.app (op ((Pseudofunctor.CoGrothendieck.map r).obj y))) := by
  obtain ⟨dm, hdm, vm⟩ := exists_carrierMap_of_face p hF hP hY E M ε e c hc m q hm
  obtain ⟨db, hdb, vb⟩ := exists_carrierMap_of_face p hF hP hY E M ε e c hc b q hb
  obtain ⟨dr, hdr, vr⟩ := exists_carrierMap_of_face p hF hP hY E M ε e c hc r q hr
  refine ⟨dm, db, dr, ?_, fun y => ⟨vm y, vb y, vr y⟩⟩
  apply carrierMap_ext_of_etale hY (pb[Y, F, q, E]) (pb[Y, F, q, E])
  rw [stackFiniteLocallyFree_toEtaleMap_comp (M₁ := pb[Y, F, q, E]), Functor.map_comp]
  haveI := isIso_dmBundleComparison q hF hY E
  let A := (dmModulePullback q hF hY).map ε.inv ≫ cmp[Y, F, q, hF, hY, E]
  haveI : IsIso A := inferInstance
  apply (cancel_epi A).mp
  refine hdm.symm.trans ?_
  rw [law]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => face[b, p, q, hb, hF, hP, hY, M, e] ≫ k) hdr).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (fun k => k ≫ etMap[Y, pb[Y, F, q, E], pb[Y, F, q, E], dr]) hdb).trans
    (Category.assoc _ _ _)

end HodgeAtoms
