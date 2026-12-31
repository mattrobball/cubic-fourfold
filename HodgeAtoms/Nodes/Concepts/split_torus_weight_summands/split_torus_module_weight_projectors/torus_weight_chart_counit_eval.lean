module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.unit_eval.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Purely categorical evaluation morphism for a pair of adjunctions `L_p ⊣ R_p` and `L_u ⊣ R_u`
with a section identification `θ : L_p ⋙ L_u ≅ 𝟭 C`: there exists `ev : R_p (L_p H) ⟶ H` such
that for every endomorphism `f` of `L_p H` whose `L_u`-pullback is `𝟙 (L_u (L_p H))`, composing
the `a_p`-transpose of `f` with `ev` yields `𝟙 H`. -/
theorem adjunction_section_eval_eq_id
    {C D : Type*} [Category C] [Category D]
    {L_p : C ⥤ D} {R_p : D ⥤ C} (a_p : L_p ⊣ R_p)
    {L_u : D ⥤ C} {R_u : C ⥤ D} (a_u : L_u ⊣ R_u)
    (θ : L_p ⋙ L_u ≅ 𝟭 C) (H : C) :
    ∃ ev : R_p.obj (L_p.obj H) ⟶ H,
      ∀ f : L_p.obj H ⟶ L_p.obj H,
        L_u.map f = 𝟙 (L_u.obj (L_p.obj H)) →
        a_p.homEquiv H (L_p.obj H) f ≫ ev = 𝟙 H := by
  let a : (L_p ⋙ L_u) ⊣ (R_u ⋙ R_p) := a_p.comp a_u
  let ψ : (R_u ⋙ R_p) ≅ 𝟭 C := conjugateIsoEquiv a Adjunction.id θ.symm
  let ev : R_p.obj (L_p.obj H) ⟶ H :=
    R_p.map (a_u.unit.app (L_p.obj H)) ≫ (R_u ⋙ R_p).map (θ.hom.app H) ≫ ψ.hom.app H
  refine ⟨ev, fun f hf => ?_⟩
  have h1 : a_p.homEquiv H (L_p.obj H) f ≫ R_p.map (a_u.unit.app (L_p.obj H)) = a.unit.app H := by
    have hnat : f ≫ a_u.unit.app (L_p.obj H) =
        a_u.unit.app (L_p.obj H) ≫ R_u.map (L_u.map f) :=
      a_u.unit.naturality f
    rw [Adjunction.homEquiv_unit, Category.assoc, ← R_p.map_comp, hnat, hf, R_u.map_id]
    change a_p.unit.app H ≫ R_p.map (a_u.unit.app (L_p.obj H) ≫ 𝟙 _) = a.unit.app H
    rw [Category.comp_id]
    simp [a, Adjunction.comp]
  have h2 : a.unit.app H ≫ (R_u ⋙ R_p).map (θ.hom.app H) = ψ.inv.app H := by
    change a.unit.app H ≫ (R_u ⋙ R_p).map (θ.symm.inv.app H) =
      (conjugateEquiv Adjunction.id a θ.symm.inv).app H
    simp [conjugateEquiv]
  calc
    a_p.homEquiv H (L_p.obj H) f ≫ ev
      = (a_p.homEquiv H (L_p.obj H) f ≫ R_p.map (a_u.unit.app (L_p.obj H))) ≫
          (R_u ⋙ R_p).map (θ.hom.app H) ≫ ψ.hom.app H := by
        simp only [ev, Category.assoc]
    _ = (a.unit.app H ≫ (R_u ⋙ R_p).map (θ.hom.app H)) ≫ ψ.hom.app H := by
        rw [h1, Category.assoc]
    _ = ψ.inv.app H ≫ ψ.hom.app H := by rw [h2]
    _ = 𝟙 H := by simp

/-- Purely categorical monoidal lemma: if a strong monoidal functor `L` sends a unit endomorphism
`m : 𝟙_ C ⟶ 𝟙_ C` to `𝟙 (L.obj (𝟙_ C))`, then `L` sends scalar multiplication by `m` on any
object `N` to `𝟙 (L.obj N)`. -/
private theorem monoidal_map_unit_mul_eq_id
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.Monoidal]
    {m : 𝟙_ C ⟶ 𝟙_ C} (hm : L.map m = 𝟙 (L.obj (𝟙_ C))) (N : C) :
    L.map ((λ_ N).inv ≫ (m ▷ N) ≫ (λ_ N).hom) = 𝟙 (L.obj N) := by
  have hwhisk : L.map (m ▷ N) = 𝟙 (L.obj (𝟙_ C ⊗ N)) := by
    have hnat : Functor.LaxMonoidal.μ L (𝟙_ C) N ≫ L.map (m ▷ N) =
        (L.map m ▷ L.obj N) ≫ Functor.LaxMonoidal.μ L (𝟙_ C) N :=
      (Functor.LaxMonoidal.μ_natural_left L m N).symm
    rw [hm, MonoidalCategory.id_whiskerRight, Category.id_comp] at hnat
    exact (cancel_epi (Functor.LaxMonoidal.μ L (𝟙_ C) N)).mp (hnat.trans (Category.comp_id _).symm)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hwhisk, Category.id_comp,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- On the direct-image lax-monoidal unit `ε : 𝟙_ P ⟶ u_* (𝟙_ Y)` along a section `u` whose
`T`-factor is the identity section `η[T.X]`, precomposing with `splitTorusMonomialMultiplication`
leaves `ε` unchanged. -/
private theorem monomial_comp_directImageEpsilon
    {S : Scheme.{u}} (r : ℕ) (YOver : StackOver S) (hY : IsDeligneMumford YOver.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X YOver).X
    let hP := groupSchemeActionProduct_isDeligneMumford T YOver hY
    ∀ (u : StackInGroupoids.Hom YOver.X P),
      Pseudofunctor.StrongTrans.vcomp u (actFst (G := T.X) YOver.toBase) =
        Pseudofunctor.StrongTrans.vcomp YOver.toBase
          (schemeStackMap ((Over.forget S).map (η[T.X]))) →
      ∀ (χ : Fin r → ℤ),
        let φ := inducedEtaleRingedToposMorphism u hP hY
        let m : 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))) ⟶
            𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))) :=
          splitTorusMonomialMultiplication YOver χ
        m ≫ Sheaf.moduleDirectImageLaxMonoidalEpsilon φ =
          Sheaf.moduleDirectImageLaxMonoidalEpsilon φ := by
  intro T P hP u hu_fst χ φ m
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
  let JP := etaleTopology P.toSchPseudofunctor
  let RP_pre := structurePresheaf P.toSchPseudofunctor
  let FP := ringCatSheaf RP
  obtain ⟨b, hb_spec, hb_unit⟩ := splitTorusMonomialMultiplication_spec YOver χ
  apply (SheafOfModules.unitHomEquiv _).injective
  apply Subtype.ext
  funext V
  have h1 : ((SheafOfModules.unitHomEquiv _ (m ≫ Sheaf.moduleDirectImageLaxMonoidalEpsilon φ)).val V) =
      ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app V)
        ((m.val.app V) (1 : FP.obj.obj V)) := by
    rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.comp_val,
      PresheafOfModules.comp_app, ModuleCat.comp_apply]
    rfl
  have h2 : ((SheafOfModules.unitHomEquiv _ (Sheaf.moduleDirectImageLaxMonoidalEpsilon φ)).val V) =
      ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app V) (1 : FP.obj.obj V) := by
    rw [SheafOfModules.unitHomEquiv_apply_coe]
    rfl
  rw [h1, h2]
  have hm1 : (m.val.app V) (1 : FP.obj.obj V) = (toSheafify JP RP_pre).app V (b.val V) := by
    have h := hb_unit V
    rw [SheafOfModules.unitHomEquiv_apply_coe] at h
    exact h
  rw [hm1]
  have heval : ∀ x : RP.obj.obj V,
      ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app V) x =
        (structureSheafRingMap u hP hY).hom.app V x := by
    intro x
    change ((Sheaf.moduleDirectImageRingMap φ).hom.app V) x = _
    rw [Sheaf.moduleDirectImageRingMap_def]
    have hφ : ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv RP RY)
        φ.structureMap = structureSheafRingMap u hP hY :=
      Equiv.apply_symm_apply _ _
    rw [hφ]
    rfl
  rw [heval, heval]
  have hmap_one :
      (structureSheafRingMap u hP hY).hom.app V 1 = sectionwiseValue u hP hY V.unop 1 := by
    have h1_toSh : (1 : RP.obj.obj V) = (toSheafify JP RP_pre).app V (1 : RP_pre.obj V) :=
      (map_one ((toSheafify JP RP_pre).app V).hom).symm
    rw [h1_toSh]
    exact structureSheafRingMap_toSheafify_app u hP hY V.unop 1
  rw [structureSheafRingMap_toSheafify_app u hP hY V.unop (b.val V), hmap_one]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  ext q
  change ((sheafificationAdjunction (etaleTopology YOver.X.toSchPseudofunctor)
    CommRingCat.{u + 1}).unit.app (structurePresheaf YOver.X.toSchPseudofunctor)).app W
    (globalFunctionsMap q.1.hom (b.val V)) =
    ((sheafificationAdjunction (etaleTopology YOver.X.toSchPseudofunctor)
      CommRingCat.{u + 1}).unit.app (structurePresheaf YOver.X.toSchPseudofunctor)).app W
    (globalFunctionsMap q.1.hom 1)
  congr 1
  apply Subtype.ext
  funext j
  rw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val]
  let jV : V.unop.V.obj.Elements := (q.1.hom.mapElements).obj j
  have hbj := hb_spec V.unop jV
  dsimp only at hbj
  rw [hbj]
  let xW : (ofAlgSpace W.unop.V).toSchPseudofunctor.obj ⟨j.1⟩ := ULift.up (Discrete.mk j.2)
  have hq_hom := (q.2.hom.as.app ⟨j.1⟩).toNatTrans.app xW
  have hfst_eq := groupSchemeActionProduct_fst_eq_of_hom hq_hom
  have hpt_fst :
      (((Pseudofunctor.StrongTrans.vcomp W.unop.v u).app ⟨j.1⟩).toFunctor.obj xW).fst.down.as =
        (((Pseudofunctor.StrongTrans.vcomp W.unop.v YOver.toBase).app ⟨j.1⟩).toFunctor.obj xW).down.as ≫
          ((Over.forget S).map (η[T.X])) := by
    have happ := congrArg
      (fun τ : StackInGroupoids.Hom YOver.X (schemeStack T.X.left) =>
        ((τ.app ⟨j.1⟩).toFunctor.obj (((W.unop.v).app ⟨j.1⟩).toFunctor.obj xW)).down.as)
      hu_fst
    have hlhs :
        (((Pseudofunctor.StrongTrans.vcomp u (actFst (G := T.X) YOver.toBase)).app ⟨j.1⟩).toFunctor.obj
          (((W.unop.v).app ⟨j.1⟩).toFunctor.obj xW)).down.as =
        (((Pseudofunctor.StrongTrans.vcomp W.unop.v u).app ⟨j.1⟩).toFunctor.obj xW).fst.down.as :=
      rfl
    have hrhs :
        (((Pseudofunctor.StrongTrans.vcomp YOver.toBase
          (schemeStackMap ((Over.forget S).map (η[T.X])))).app ⟨j.1⟩).toFunctor.obj
          (((W.unop.v).app ⟨j.1⟩).toFunctor.obj xW)).down.as =
        (((Pseudofunctor.StrongTrans.vcomp W.unop.v YOver.toBase).app ⟨j.1⟩).toFunctor.obj xW).down.as ≫
          ((Over.forget S).map (η[T.X])) := by
      rw [schemeStackMap_def]
      rfl
    exact hlhs.symm.trans (happ.trans hrhs)
  have ht_eq :
      (((V.unop.v.app ⟨jV.1⟩).toFunctor.obj (ULift.up (Discrete.mk jV.2))).fst.down.as) =
      (((Pseudofunctor.StrongTrans.vcomp W.unop.v YOver.toBase).app ⟨j.1⟩).toFunctor.obj xW).down.as ≫
        ((Over.forget S).map (η[T.X])) :=
    hfst_eq.trans hpt_fst
  rw [ht_eq, op_comp, Functor.map_comp]
  change (Scheme.Γ.map _) ((Scheme.Γ.map ((Over.forget S).map (η[T.X])).op) (splitTorusMonomial S χ)) = 1
  rw [splitTorusMonomial_pullback_one S χ, map_one]

/-- Purely categorical transport of `G.map f = 𝟙 (G.obj X)` along a functor equality `F = G`. -/
private theorem functor_map_eq_id_of_eq
    {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (h : F = G)
    {X : C} {f : X ⟶ X} (hf : G.map f = 𝟙 (G.obj X)) :
    F.map f = 𝟙 (F.obj X) := by
  subst h
  exact hf

/-- Purely categorical monoidal lemma: if `adj : L ⊣ R` with `R` lax monoidal and the mate
oplax unit `η : L (𝟙_ C) ⟶ 𝟙_ D` is an isomorphism, then any `m : 𝟙_ C ⟶ 𝟙_ C` satisfying
`m ≫ ε_R = ε_R` satisfies `L.map m = 𝟙 (L.obj (𝟙_ C))`. -/
private theorem leftAdjoint_map_eq_id_of_comp_eps
    {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (instR : R.LaxMonoidal)
    (hIso : @IsIso D _ _ _ (@Functor.OplaxMonoidal.η _ _ _ _ _ _ L
      (@Adjunction.leftAdjointOplaxMonoidal _ _ _ _ _ _ L R adj instR)))
    {m : 𝟙_ C ⟶ 𝟙_ C}
    (hm : m ≫ @Functor.LaxMonoidal.ε _ _ _ _ _ _ R instR =
      @Functor.LaxMonoidal.ε _ _ _ _ _ _ R instR) :
    L.map m = 𝟙 (L.obj (𝟙_ C)) := by
  let _ : R.LaxMonoidal := instR
  let _ : L.OplaxMonoidal := adj.leftAdjointOplaxMonoidal
  have _ : IsIso (Functor.OplaxMonoidal.η L) := hIso
  have hη_eq : adj.homEquiv (𝟙_ C) (𝟙_ D) (Functor.OplaxMonoidal.η L) =
      Functor.LaxMonoidal.ε R := by
    rw [Adjunction.leftAdjointOplaxMonoidal_η]
    exact Equiv.apply_symm_apply _ _
  have hcomp_η : L.map m ≫ Functor.OplaxMonoidal.η L = Functor.OplaxMonoidal.η L := by
    apply (adj.homEquiv (𝟙_ C) (𝟙_ D)).injective
    rw [Adjunction.homEquiv_naturality_left, hη_eq]
    exact hm
  exact (cancel_mono (Functor.OplaxMonoidal.η L)).mp (hcomp_η.trans (Category.id_comp _).symm)

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback
  inducedEtaleRingedToposMorphism in
/-- For a Deligne–Mumford stack `YOver` over `S` and a morphism `u : YOver.X ⟶ T ×_S YOver`
whose `T`-factor is the identity section `η[T.X]`, pulling back scalar multiplication by the
Laurent monomial `χ` along `u` yields the identity endomorphism of `u^* N`. -/
theorem unitPullback_monomialMul_eq_id
    {S : Scheme.{u}} (r : ℕ) (YOver : StackOver S) (hY : IsDeligneMumford YOver.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X YOver).X
    let hP := groupSchemeActionProduct_isDeligneMumford T YOver hY
    ∀ (u : StackInGroupoids.Hom YOver.X P),
      Pseudofunctor.StrongTrans.vcomp u (actFst (G := T.X) YOver.toBase) =
        Pseudofunctor.StrongTrans.vcomp YOver.toBase
          (schemeStackMap ((Over.forget S).map (η[T.X]))) →
      ∀ (χ : Fin r → ℤ) (N : DifferentialStackModules P),
        (dmModulePullback u hP hY).map
          ((λ_ N).inv ≫ (splitTorusMonomialMultiplication YOver χ ▷ N) ≫ (λ_ N).hom) = 𝟙 _ := by
  intro T P hP u hu_fst χ N
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism u hP hY
  let FP := ringCatSheaf RP
  let m : 𝟙_ (SheafOfModules.{u + 1} FP) ⟶ 𝟙_ (SheafOfModules.{u + 1} FP) :=
    splitTorusMonomialMultiplication YOver χ
  have hm_eps := monomial_comp_directImageEpsilon r YOver hY u hu_fst χ
  let L := Sheaf.modulePullback RP RY φ
  let adj : L ⊣ Sheaf.moduleDirectImage φ := Sheaf.modulePullbackDirectImageAdjunction RP RY φ
  have hLm : L.map m = 𝟙 (L.obj (𝟙_ (SheafOfModules.{u + 1} FP))) :=
    leftAdjoint_map_eq_id_of_comp_eps adj
      (Sheaf.moduleDirectImageLaxMonoidal RP RY φ)
      (Sheaf.modulePullbackOplaxMonoidalIsIso RP RY φ).1
      hm_eps
  have hL : L.map ((λ_ N).inv ≫ (m ▷ N) ≫ (λ_ N).hom) = 𝟙 (L.obj N) :=
    @monoidal_map_unit_mul_eq_id _ _ _ _ _ _ L
      (Sheaf.modulePullbackMonoidal RP RY φ) m hLm N
  exact functor_map_eq_id_of_eq (dmModulePullback_def u hP hY) hL

end HodgeAtoms
