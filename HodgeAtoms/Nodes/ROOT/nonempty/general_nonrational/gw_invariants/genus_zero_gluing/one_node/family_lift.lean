module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- A functor into a full sub-pseudofunctor from a functor whose values satisfy the property. -/
private theorem exists_lift_property {C D : Type*} [Category* C] [Category* D]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (P : F.ObjectProperty) [P.IsClosedUnderMapObj]
    (H : D ⥤ F.CoGrothendieck) (h : ∀ z, P.prop ⟨op (H.obj z).base⟩ (H.obj z).fiber) :
    ∃ (G : D ⥤ P.fullsubcategory.CoGrothendieck)
      (ε : G ⋙ Pseudofunctor.CoGrothendieck.map P.ι ≅ H),
      G ⋙ Pseudofunctor.CoGrothendieck.forget _ = H ⋙ Pseudofunctor.CoGrothendieck.forget _ ∧
      ∀ z, ∃ hz : (G.obj z).base = (H.obj z).base, (ε.hom.app z).base = eqToHom hz := by
  let I := Pseudofunctor.CoGrothendieck.map P.ι
  have hf : I.Faithful := ⟨by
    rintro A B ⟨b, f⟩ ⟨b', f'⟩ h
    have hb : b = b' := congrArg Pseudofunctor.CoGrothendieck.Hom.base h
    subst hb
    have hfib := (Pseudofunctor.CoGrothendieck.Hom.congr h).trans (Category.comp_id _)
    have k : f.hom = f'.hom :=
      (Category.comp_id f.hom).symm.trans (hfib.trans (Category.comp_id f'.hom))
    exact congrArg _ (ObjectProperty.hom_ext _ k)⟩
  let o (z : D) : P.fullsubcategory.CoGrothendieck := ⟨(H.obj z).base, ⟨(H.obj z).fiber, h z⟩⟩
  let m {z w : D} (k : z ⟶ w) : o z ⟶ o w := ⟨(H.map k).base, ObjectProperty.homMk (H.map k).fiber⟩
  have hm {z w : D} (k : z ⟶ w) : I.map (m k) = H.map k := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    exact (Category.comp_id (H.map k).fiber).trans (Category.comp_id (H.map k).fiber).symm
  let G : D ⥤ P.fullsubcategory.CoGrothendieck :=
    { obj := o
      map := m
      map_id := fun z => I.map_injective ((hm _).trans ((H.map_id z).trans (I.map_id (o z)).symm))
      map_comp := fun k l => I.map_injective ((hm _).trans ((H.map_comp k l).trans
        ((congrArg₂ (· ≫ ·) (hm k) (hm l)).symm.trans (I.map_comp (m k) (m l)).symm))) }
  refine ⟨G, NatIso.ofComponents (fun z => Iso.refl _) (fun {z w} k => ?_), rfl,
    fun z => ⟨rfl, rfl⟩⟩
  exact (Category.comp_id _).trans ((hm k).trans (Category.id_comp _).symm)

/-- A compatible system of stable families over the objects of a stack over `ℂ` is given by a map
to the stable-map stack. -/
theorem stableMapHom_of_family (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    {Q : StackOver (Spec (.of ℂ))}
    (H : Pseudofunctor.CoGrothendieck Q.X.toSchPseudofunctor ⥤ Fam(Y.structureMap,n))
    (hH : H ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ Over.forget _ =
      Pseudofunctor.CoGrothendieck.forget _)
    (hs : ∀ z, (H.obj z).base.hom = eqToHom (Functor.congr_obj hH z) ≫ Q.str z.fiber)
    (hP : ∀ z, (degreeStableMapProperty Y n β).prop ⟨op (H.obj z).base⟩ (H.obj z).fiber) :
    ∃ (g : StackOver.Hom Q (stableMapDMRealization Y n β))
      (ε : Pseudofunctor.CoGrothendieck.map g.left ⋙ stableMapFamily Y n β ≅ H),
      ∀ z, ∃ hz : (((Pseudofunctor.CoGrothendieck.map g.left ⋙ stableMapFamily Y n β).obj z).base.left) =
          (H.obj z).base.left, (ε.hom.app z).base.left = eqToHom hz := by
  have := degreeStableMapProperty_isClosed Y n β
  let P := degreeStableMapProperty Y n β
  let K := P.fullsubcategory
  let M := stableMapDMRealization Y n β
  obtain ⟨G, δ, hG, hδ⟩ := exists_lift_property P H hP
  have hG' : G ⋙ totalProj K = Pseudofunctor.CoGrothendieck.forget Q.X.toSchPseudofunctor :=
    (congrArg (· ⋙ Over.forget (Spec (.of ℂ))) hG).trans hH
  let c := sliceExtensionTotalComparison K
  have : c.IsEquivalence := sliceExtensionTotalComparison_isEquivalence K
  have key (T : Scheme.{0}) (v : (totalProj K).Fiber T) : (totalProj K).obj v.1 = T := v.2
  have hobj (z : Pseudofunctor.CoGrothendieck (sliceExtension K)) :
      (totalProj K).obj (c.obj z) = z.base := key z.base z.fiber
  have hc : c ⋙ totalProj K = Pseudofunctor.CoGrothendieck.forget (sliceExtension K) :=
    CategoryTheory.Functor.ext hobj (fun z w k => by
      have h := sliceExtensionTotalComparison_map_base_left K k
      change (c.map k).base.left = eqToHom (hobj z) ≫ k.base ≫ eqToHom (hobj w).symm
      rw [← h]
      simp [c])
  obtain ⟨α, ε, hε⟩ := exists_strongTrans_of_model (F := Q.X.toSchPseudofunctor)
    (H := sliceExtension K) (fun U => M.X.isGroupoid U.unop) (totalProj K) c hc G hG'
  let A (z : Q.X.toSchPseudofunctor.CoGrothendieck) := c.obj ((Pseudofunctor.CoGrothendieck.map α).obj z)
  have base (z) : ∃ h : (A z).base.left = (H.obj z).base.left,
      (ε.hom.app z).base.left ≫ (δ.hom.app z).base.left = eqToHom h := by
    obtain ⟨h1, k1⟩ := hε z
    obtain ⟨h2, k2⟩ := hδ z
    have k1' : (ε.hom.app z).base.left = eqToHom h1 := k1
    refine ⟨h1.trans (congrArg (·.left) h2), ?_⟩
    rw [k1', k2, over_eqToHom_left_congr]
    exact eqToHom_trans _ _
  have hstr (T : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
      M.str ((α.app ⟨op T⟩).toFunctor.obj x) = Q.str x := by
    let z : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
    obtain ⟨h, k⟩ := base z
    have w : eqToHom h ≫ (H.obj z).base.hom = (A z).base.hom := by
      rw [← k]
      exact Over.w ((ε.hom.app z).base ≫ (δ.hom.app z).base)
    have u : (A z).base.left = T := hobj ((Pseudofunctor.CoGrothendieck.map α).obj z)
    have s : eqToHom u ≫ M.str ((α.app ⟨op T⟩).toFunctor.obj x) = (A z).base.hom := by
      have key (v : (totalProj K).Fiber T) : eqToHom v.2 ≫ M.str v = v.1.base.hom := by
        obtain ⟨v, rfl⟩ := v
        exact Category.id_comp _
      exact key ((α.app ⟨op T⟩).toFunctor.obj x)
    rw [← cancel_epi (eqToHom u), s, ← w, hs z]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Q.str x) (eqToHom_trans _ _))
  refine ⟨StackOver.Hom.mk' (𝒴 := M) α hstr,
    Functor.isoWhiskerRight ε (Pseudofunctor.CoGrothendieck.map P.ι) ≪≫ δ, fun z => ?_⟩
  exact base z

end HodgeAtoms
