module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.comparison_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.face_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.faithfulness.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

/-! # Lifts of a linearization to the big flat site -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe v w u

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

/-- A map `c` of the big flat pullback of a bundle `E` lifts the inverse of an automorphism of the
étale pullback of a module `M`, through an isomorphism of the étale module of `E` with `M`. -/
structure IsLinearizationLift {P F : StackInGroupoids.{u}} (p : StackInGroupoids.Hom P F)
    (hF : IsDeligneMumford F) (hP : IsDeligneMumford P) (E : StackFiniteLocallyFreeModule F)
    (M : DifferentialStackModules F) (ε : et[F, E] ≅ M)
    (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback p hF hP).obj M)
    (c : (pb[P, F, p, E]).carrier ⟶ (pb[P, F, p, E]).carrier) : Prop where
  /-- The square of the linearization, the comparison and the lift. -/
  square : (dmModulePullback p hF hP).map ε.hom ≫ lin.hom ≫ (dmModulePullback p hF hP).map ε.inv ≫
    cmp[P, F, p, hF, hP, E] ≫ etMap[P, pb[P, F, p, E], pb[P, F, p, E], c] =
      cmp[P, F, p, hF, hP, E]

/-- A product law for endomorphisms in a family of modules is transported along an equality of
indices. -/
theorem endomorphism_comp_of_heq {I : Type*} (R : I → RingCat.{v}) (N : ∀ i, ModuleCat.{w} (R i))
    {i j : I} (hij : i = j) {a₁ a₂ a₃ : N i ⟶ N i} {b₁ b₂ b₃ : N j ⟶ N j} (h₁ : HEq a₁ b₁)
    (h₂ : HEq a₂ b₂) (h₃ : HEq a₃ b₃) (h : a₁ = a₂ ≫ a₃) : b₁ = b₂ ≫ b₃ := by
  subst hij
  cases h₁
  cases h₂
  cases h₃
  exact h

/-- An endomorphism in a family of modules is the identity if it is so after an equality of
indices. -/
theorem endomorphism_eq_id_of_heq {I : Type*} (R : I → RingCat.{v}) (N : ∀ i, ModuleCat.{w} (R i))
    {i j : I} (hij : i = j) {a : N i ⟶ N i} {b : N j ⟶ N j} (h : HEq a b) (ha : a = 𝟙 _) :
    b = 𝟙 _ := by
  subst hij
  cases h
  exact ha

/-- A functor which sends an isomorphism to the identity sends its inverse to the identity. -/
theorem map_inv_eq_id_of_map_hom {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) {X : C}
    (e : X ≅ X) (h : L.map e.hom = 𝟙 _) : L.map e.inv = 𝟙 _ := by
  have h' : L.map e.hom ≫ L.map e.inv = 𝟙 _ := by
    rw [← L.map_comp, e.hom_inv_id, L.map_id]
  rwa [h, Category.id_comp] at h'

variable {Y P F : StackInGroupoids.{u}} (p : StackInGroupoids.Hom P F)
  (hF : IsDeligneMumford F) (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
  (E : StackFiniteLocallyFreeModule F) (M : DifferentialStackModules F) (ε : et[F, E] ≅ M)
  (lin : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback p hF hP).obj M)

/-- A linearization whose action map equals the projection, read as an automorphism of the pullback
along the projection. -/
theorem linearization_congr_of_heq (a : StackInGroupoids.Hom P F) (ha : a = p)
    (l : (dmModulePullback p hF hP).obj M ≅ (dmModulePullback a hF hP).obj M) (h : HEq lin l) :
    l.hom ≫ (dmModulePullbackCongr hF hP ha).hom.app M = lin.hom := by
  subst ha
  cases h
  rw [dmModulePullbackCongr_def, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

variable (c : (pb[P, F, p, E]).carrier ⟶ (pb[P, F, p, E]).carrier)
  (hc : IsLinearizationLift p hF hP E M ε lin c)

include hc

/-- The lift of the inverse of a linearization, moved across the comparison. -/
theorem carrierLinearization_inv :
    lin.inv ≫ (dmModulePullback p hF hP).map ε.inv ≫ cmp[P, F, p, hF, hP, E] =
      ((dmModulePullback p hF hP).map ε.inv ≫ cmp[P, F, p, hF, hP, E]) ≫
        etMap[P, pb[P, F, p, E], pb[P, F, p, E], c] := by
  have h : lin.hom ≫ ((dmModulePullback p hF hP).map ε.inv ≫ cmp[P, F, p, hF, hP, E]) ≫
      etMap[P, pb[P, F, p, E], pb[P, F, p, E], c] =
      (dmModulePullback p hF hP).map ε.inv ≫ cmp[P, F, p, hF, hP, E] := by
    refine Eq.trans ?_ (congrArg (fun k => (dmModulePullback p hF hP).map ε.inv ≫ k) hc.square)
    rw [← Category.assoc ((dmModulePullback p hF hP).map ε.inv), ← Functor.map_comp,
      ε.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  exact (Iso.inv_comp_eq lin).mpr h.symm

/-- If the linearization is the identity after pullback along a map, the lift is the identity at
every test which comes through that map. -/
theorem carrierLinearization_eq_id (u : StackInGroupoids.Hom F P)
    (hu : (dmModulePullback u hP hF).map lin.inv = 𝟙 _)
    (x : F.toSchPseudofunctor.CoGrothendieck) :
    c.val.app (op ((Pseudofunctor.CoGrothendieck.map u).obj x)) = 𝟙 _ := by
  let A := (dmModulePullback p hF hP).map ε.inv ≫ cmp[P, F, p, hF, hP, E]
  have := isIso_dmBundleComparison p hF hP E
  have : IsIso A := inferInstance
  have h := carrierLinearization_inv p hF hP E M ε lin c hc
  have hR : (dmModulePullback u hP hF).map etMap[P, pb[P, F, p, E], pb[P, F, p, E], c] = 𝟙 _ := by
    have h' : (dmModulePullback u hP hF).map A ≫
        (dmModulePullback u hP hF).map etMap[P, pb[P, F, p, E], pb[P, F, p, E], c] =
          (dmModulePullback u hP hF).map A :=
      ((dmModulePullback u hP hF).map_comp A _).symm.trans
        ((congrArg (fun k => (dmModulePullback u hP hF).map k) h.symm).trans
          (((dmModulePullback u hP hF).map_comp lin.inv A).trans
            ((congrArg (fun k => k ≫ (dmModulePullback u hP hF).map A) hu).trans
              (Category.id_comp _))))
    exact (cancel_epi ((dmModulePullback u hP hF).map A)).mp (h'.trans (Category.comp_id _).symm)
  have hn := dmBundleComparison_naturality u hP hF (A := pb[P, F, p, E]) (B := pb[P, F, p, E]) c
  rw [hR, Category.id_comp] at hn
  have := isIso_dmBundleComparison u hP hF pb[P, F, p, E]
  have hid : stackFiniteLocallyFree_pullbackMap (W := F) (Z := P) u c = 𝟙 _ := by
    apply carrierMap_ext_of_etale hF
    have h₁ := (cancel_epi _).mp ((Category.comp_id _).trans hn)
    refine h₁.symm.trans ?_
    rw [stackFiniteLocallyFree_toEtaleMap_id]
    exact (CategoryTheory.Functor.map_id _ _).symm
  exact (congrArg (fun k => k.app (op x)) (stackFiniteLocallyFree_pullbackMap_val u c)).symm.trans
    (congrArg (fun k => k.val.app (op x)) hid)

/-- If the linearization is the identity after pullback along a map, the value of the lift at a
test which comes through that map, read on the sections over one test, is the identity. -/
theorem carrierLinearization_eq_id_at (u : StackInGroupoids.Hom F P)
    (hu : (dmModulePullback u hP hF).map lin.inv = 𝟙 _)
    (x : F.toSchPseudofunctor.CoGrothendieck) {w : P.toSchPseudofunctor.CoGrothendieck}
    (hw : (Pseudofunctor.CoGrothendieck.map u).obj x = w)
    (hx : (Pseudofunctor.CoGrothendieck.map p).obj w = x)
    (e : E.carrier.val.obj (op x) ⟶ E.carrier.val.obj (op x)) (k : HEq (c.val.app (op w)) e) :
    e = 𝟙 _ := by
  have h := carrierLinearization_eq_id p hF hP E M ε lin c hc u hu x
  subst hw
  exact endomorphism_eq_id_of_heq _ (fun z => E.carrier.val.obj (op z)) hx
    (a := c.val.app (op ((Pseudofunctor.CoGrothendieck.map u).obj x))) k h

/-- If three faces of a linearization satisfy a product law, so do the values of the lift at the
three images of a test, read as endomorphisms of the sections over one test. -/
theorem carrierLinearization_comp_at (m b r : StackInGroupoids.Hom Y P)
    (q : StackInGroupoids.Hom Y F) (hm : m.vcomp p = q) (hb : b.vcomp p = q) (hr : r.vcomp p = q)
    (law : face[m, p, q, hm, hF, hP, hY, M, lin.inv] =
      face[b, p, q, hb, hF, hP, hY, M, lin.inv] ≫ face[r, p, q, hr, hF, hP, hY, M, lin.inv])
    (y : Y.toSchPseudofunctor.CoGrothendieck) (x : F.toSchPseudofunctor.CoGrothendieck)
    (hx : (Pseudofunctor.CoGrothendieck.map q).obj y = x)
    {w₁ w₂ w₃ : P.toSchPseudofunctor.CoGrothendieck}
    (h₁ : (Pseudofunctor.CoGrothendieck.map m).obj y = w₁)
    (h₂ : (Pseudofunctor.CoGrothendieck.map b).obj y = w₂)
    (h₃ : (Pseudofunctor.CoGrothendieck.map r).obj y = w₃)
    (e₁ e₂ e₃ : E.carrier.val.obj (op x) ⟶ E.carrier.val.obj (op x))
    (k₁ : HEq (c.val.app (op w₁)) e₁) (k₂ : HEq (c.val.app (op w₂)) e₂)
    (k₃ : HEq (c.val.app (op w₃)) e₃) : e₁ = e₂ ≫ e₃ := by
  obtain ⟨dm, db, dr, hd, hv⟩ := carrierMap_face_comp p hF hP hY E M ε lin.inv c
    (carrierLinearization_inv p hF hP E M ε lin c hc) m b r q hm hb hr law
  subst h₁ h₂ h₃
  have hd' : dm.val.app (op y) = db.val.app (op y) ≫ dr.val.app (op y) :=
    congrArg (fun k => k.val.app (op y)) hd
  exact endomorphism_comp_of_heq _ (fun z => E.carrier.val.obj (op z)) hx
    (a₁ := dm.val.app (op y)) (a₂ := db.val.app (op y)) (a₃ := dr.val.app (op y))
    ((hv y).1.trans k₁) ((hv y).2.1.trans k₂) ((hv y).2.2.trans k₃) hd'

end HodgeAtoms
