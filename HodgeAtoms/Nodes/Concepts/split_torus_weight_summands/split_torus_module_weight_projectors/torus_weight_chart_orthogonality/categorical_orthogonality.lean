module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.cat_strongTrans_eq_of_transport
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.comp
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.schemeStackPullbackPair_hasTransportNaturality
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_fst
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair_snd
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isQuasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] CategoryTheory.uliftCategory

/-- Module pullback along a morphism of Deligne–Mumford stacks preserves quasi-coherence. -/
theorem dmModulePullback_isQuasicoherent
    {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (M : DifferentialStackModules Z)
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
      ((dmModulePullback g hZ hY).obj M) := by
  rw [dmModulePullback_def]
  let RZ := structureSheafCommRing Z.toSchPseudofunctor
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hZ hY
  have h1 := Sheaf.moduleInverseImage_isQuasicoherent φ.geometric RZ M hM
  let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app (ringCatSheaf RY)
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  let := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
  exact Sheaf.scalarExtension_isQuasicoherent α ((Sheaf.moduleInverseImage φ.geometric RZ).obj M) h1

attribute [local irreducible] Sheaf.moduleDirectImage inducedEtaleRingedToposMorphism

/-- For the trivial group action, the rebracketing morphism followed by the nested second projection
equals `faceDrop`. -/
theorem trivialAction_assoc_proj {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    Pseudofunctor.StrongTrans.vcomp (trivialDmStackGroupAction T Y).assoc
        (groupSchemeActionProjectionPseudofunctor T.X
          (groupSchemeActionProduct T.X
            ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
              (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩)) =
      (trivialDmStackGroupAction T Y).faceDrop :=
  schemeStackPullbackPair_snd _ _ _

/-- Pairing two morphisms that both have transport naturality into a two-fibre product over
`schemeStack S` has transport naturality. -/
private theorem pullbackPair_hasTransportNaturality_of_both {S : Scheme.{u}}
    {A B K : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom A (schemeStack S)}
    {g : StackInGroupoids.Hom B (schemeStack S)}
    (α : StackInGroupoids.Hom K A) (β : StackInGroupoids.Hom K B)
    (h : Pseudofunctor.StrongTrans.vcomp α f = Pseudofunctor.StrongTrans.vcomp β g)
    (hα : StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨K.toSchPseudofunctor, fun U => K.isGroupoid U.unop, K.isStack⟩)
      (L := ⟨A.toSchPseudofunctor, fun U => A.isGroupoid U.unop, A.isStack⟩)
      (Bicategory.InducedBicategory.mkHom α))
    (hβ : StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨K.toSchPseudofunctor, fun U => K.isGroupoid U.unop, K.isStack⟩)
      (L := ⟨B.toSchPseudofunctor, fun U => B.isGroupoid U.unop, B.isStack⟩)
      (Bicategory.InducedBicategory.mkHom β)) :
    StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨K.toSchPseudofunctor, fun U => K.isGroupoid U.unop, K.isStack⟩)
      (L := ⟨(twoFibreProductStack f g).toSchPseudofunctor,
        fun U => (twoFibreProductStack f g).isGroupoid U.unop,
        (twoFibreProductStack f g).isStack⟩)
      (Bicategory.InducedBicategory.mkHom (schemeStackPullbackPair α β h)) := by
  intro V W v x
  let pair := schemeStackPullbackPair α β h
  let P := twoFibreProductStack f g
  let lhs := (pair.app W).toFunctor.obj ((K.toSchPseudofunctor.map v).toFunctor.obj x)
  let rhs := (P.toSchPseudofunctor.map v).toFunctor.obj ((pair.app V).toFunctor.obj x)
  obtain ⟨e₁, he₁⟩ := hα v x
  obtain ⟨e₂, he₂⟩ := hβ v x
  have e : lhs = rhs := by
    have hf : lhs.fst = rhs.fst := e₁
    have hs : lhs.snd = rhs.snd := e₂
    generalize lhs = a at hf hs ⊢
    generalize rhs = b at hf hs ⊢
    cases a; cases b; cases hf; cases hs
    congr 1
    exact Iso.ext Discrete.hom_eq
  refine ⟨e, ?_⟩
  apply CategoricalPullback.hom_ext
  · let π₁ := CategoricalPullback.π₁ (f.app W).toFunctor (g.app W).toFunctor
    exact he₁.trans (eqToHom_map π₁ e).symm
  · let π₂ := CategoricalPullback.π₂ (f.app W).toFunctor (g.app W).toFunctor
    exact he₂.trans (eqToHom_map π₂ e).symm

/-- Extensionality for objects of a fibre product of stacks over `schemeStack S`. -/
private theorem twoFibreProductStack_obj_ext {S : Scheme.{u}}
    {A₁ A₂ : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom A₁ (schemeStack S)}
    {g : StackInGroupoids.Hom A₂ (schemeStack S)}
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x y : (twoFibreProductStack f g).toSchPseudofunctor.obj V}
    (hf : x.fst = y.fst) (hs : x.snd = y.snd) : x = y := by
  cases x; cases y; cases hf; cases hs
  congr 1
  exact Iso.ext Discrete.hom_eq

/-- Heterogeneous extensionality for morphisms in a fibre product of stacks over `schemeStack S`. -/
private theorem twoFibreProductStack_hom_heq {S : Scheme.{u}}
    {A₁ A₂ : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom A₁ (schemeStack S)}
    {g : StackInGroupoids.Hom A₂ (schemeStack S)}
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {x x' y y' : (twoFibreProductStack f g).toSchPseudofunctor.obj V}
    {k : x ⟶ y} {l : x' ⟶ y'}
    (hx : x = x') (hy : y = y')
    (hf : HEq k.fst l.fst) (hs : HEq k.snd l.snd) : HEq k l := by
  subst hx; subst hy
  exact heq_of_eq (CategoricalPullback.hom_ext (eq_of_heq hf) (eq_of_heq hs))

/-- The identity stack morphism has transport naturality. -/
private theorem strongTrans_id_hasTransportNaturality (X : StackInGroupoids.{u}) :
    StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨X.toSchPseudofunctor, fun U => X.isGroupoid U.unop, X.isStack⟩)
      (L := ⟨X.toSchPseudofunctor, fun U => X.isGroupoid U.unop, X.isStack⟩)
      (Bicategory.InducedBicategory.mkHom
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)) := by
  intro V W v x
  exact ⟨rfl, by simp [Pseudofunctor.StrongTrans.id, eqToHom_refl]⟩

/-- Vertical composition of stack morphisms with transport naturality has transport naturality. -/
private theorem strongTrans_vcomp_hasTransportNaturality
    {A B C : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom A B) (ψ : StackInGroupoids.Hom B C)
    (hφ : StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨A.toSchPseudofunctor, fun U => A.isGroupoid U.unop, A.isStack⟩)
      (L := ⟨B.toSchPseudofunctor, fun U => B.isGroupoid U.unop, B.isStack⟩)
      (Bicategory.InducedBicategory.mkHom φ))
    (hψ : StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨B.toSchPseudofunctor, fun U => B.isGroupoid U.unop, B.isStack⟩)
      (L := ⟨C.toSchPseudofunctor, fun U => C.isGroupoid U.unop, C.isStack⟩)
      (Bicategory.InducedBicategory.mkHom ψ)) :
    StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨A.toSchPseudofunctor, fun U => A.isGroupoid U.unop, A.isStack⟩)
      (L := ⟨C.toSchPseudofunctor, fun U => C.isGroupoid U.unop, C.isStack⟩)
      (Bicategory.InducedBicategory.mkHom (Pseudofunctor.StrongTrans.vcomp φ ψ)) :=
  hφ.comp hψ

/-- Abstract strict two-sided inverse for the rebracketing morphism
`ass : (G ×_S G) ×_S YOver ⟶ G ×_S (G ×_S YOver)` over an arbitrary `G : Over S` and
`YOver : StackOver S`. -/
private theorem assoc_hasInverse_abstract {S : Scheme.{u}} (G : Over S)
    (YOver : StackOver S)
    (ass : StackInGroupoids.Hom
      (tripDom (G := G) YOver.toBase)
      (groupSchemeActionProduct G (groupSchemeActionProduct G YOver)).X)
    (h_ass_obj : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (tripDom (G := G) YOver.toBase).toSchPseudofunctor.obj V),
      ((ass.app V).toFunctor.obj x).fst = x.fst.fst ∧
      ((ass.app V).toFunctor.obj x).snd.fst = x.fst.snd ∧
      ((ass.app V).toFunctor.obj x).snd.snd = x.snd)
    (h_ass_map : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {x y : (tripDom (G := G) YOver.toBase).toSchPseudofunctor.obj V} (k : x ⟶ y),
      HEq ((ass.app V).toFunctor.map k).snd.snd k.snd)
    (h_ass_transport : StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨(tripDom (G := G) YOver.toBase).toSchPseudofunctor,
        fun U => (tripDom (G := G) YOver.toBase).isGroupoid U.unop,
        (tripDom (G := G) YOver.toBase).isStack⟩)
      (L := ⟨(groupSchemeActionProduct G (groupSchemeActionProduct G YOver)).X.toSchPseudofunctor,
        fun U => (groupSchemeActionProduct G (groupSchemeActionProduct G YOver)).X.isGroupoid U.unop,
        (groupSchemeActionProduct G (groupSchemeActionProduct G YOver)).X.isStack⟩)
      (Bicategory.InducedBicategory.mkHom ass)) :
    ∃ inv : StackInGroupoids.Hom
        (groupSchemeActionProduct G (groupSchemeActionProduct G YOver)).X
        (tripDom (G := G) YOver.toBase),
      Pseudofunctor.StrongTrans.vcomp ass inv =
        Pseudofunctor.StrongTrans.id (tripDom (G := G) YOver.toBase).toSchPseudofunctor ∧
      Pseudofunctor.StrongTrans.vcomp inv ass =
        Pseudofunctor.StrongTrans.id
          (groupSchemeActionProduct G (groupSchemeActionProduct G YOver)).X.toSchPseudofunctor := by
  let P_over := groupSchemeActionProduct G YOver
  let Q_over := groupSchemeActionProduct G P_over
  let groupBase : StackInGroupoids.Hom (schemeStack G.left) (schemeStack S) := groupToBase
  let sqBase : StackInGroupoids.Hom (gSq (G := G)) (schemeStack S) := gSqToS
  let nested₁ : StackInGroupoids.Hom Q_over.X (schemeStack G.left) :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} groupBase P_over.toBase
  let nested₂ : StackInGroupoids.Hom Q_over.X P_over.X :=
    groupSchemeActionProjectionPseudofunctor G P_over
  let q : StackInGroupoids.Hom P_over.X YOver.X :=
    groupSchemeActionProjectionPseudofunctor G YOver
  have hPairG : Pseudofunctor.StrongTrans.vcomp nested₁ groupBase =
      Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp nested₂ (actFst (G := G) YOver.toBase)) groupBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact (Discrete.eq_of_hom x.iso.hom).trans (Discrete.eq_of_hom x.snd.iso.inv)
  let pairG : StackInGroupoids.Hom Q_over.X (gSq (G := G)) :=
    schemeStackPullbackPair (f := groupBase) (g := groupBase) nested₁
      (Pseudofunctor.StrongTrans.vcomp nested₂ (actFst (G := G) YOver.toBase)) hPairG
  have hInv : Pseudofunctor.StrongTrans.vcomp pairG sqBase =
      Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp nested₂ q) YOver.toBase := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    exact Discrete.eq_of_hom x.iso.hom
  let inv : StackInGroupoids.Hom Q_over.X (tripDom (G := G) YOver.toBase) :=
    schemeStackPullbackPair (f := sqBase) (g := YOver.toBase) pairG
      (Pseudofunctor.StrongTrans.vcomp nested₂ q) hInv
  let toOn (X : StackInGroupoids.{u}) :
      StackInGroupoidsOn.{u + 1, u, u, u + 1} Scheme.fppfTopology :=
    ⟨X.toSchPseudofunctor, fun U => X.isGroupoid U.unop, X.isStack⟩
  let mkOn {X₁ X₂ : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X₁ X₂) :
      toOn X₁ ⟶ toOn X₂ :=
    Bicategory.InducedBicategory.mkHom φ
  have nested₂Transport : StackMorphismHasTransportNaturality (mkOn nested₂) :=
    fun _ _ => ⟨rfl, rfl⟩
  have qTransport : StackMorphismHasTransportNaturality (mkOn q) :=
    fun _ _ => ⟨rfl, rfl⟩
  have actFstTransport : StackMorphismHasTransportNaturality (mkOn (actFst (G := G) YOver.toBase)) :=
    fun _ _ => ⟨rfl, rfl⟩
  have pairGTransport : StackMorphismHasTransportNaturality (mkOn pairG) :=
    schemeStackPullbackPair_hasTransportNaturality (f := groupBase) (g := groupBase) _ _ _
      (strongTrans_vcomp_hasTransportNaturality nested₂ (actFst (G := G) YOver.toBase)
        nested₂Transport actFstTransport)
  have invTransport : StackMorphismHasTransportNaturality (mkOn inv) :=
    pullbackPair_hasTransportNaturality_of_both (f := sqBase) (g := YOver.toBase) pairG
      (Pseudofunctor.StrongTrans.vcomp nested₂ q) hInv pairGTransport
      (strongTrans_vcomp_hasTransportNaturality nested₂ q nested₂Transport qTransport)
  have idTripTransport : StackMorphismHasTransportNaturality
      (mkOn (Pseudofunctor.StrongTrans.id (tripDom (G := G) YOver.toBase).toSchPseudofunctor)) :=
    strongTrans_id_hasTransportNaturality (tripDom (G := G) YOver.toBase)
  have idQTransport : StackMorphismHasTransportNaturality
      (mkOn (Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor)) :=
    strongTrans_id_hasTransportNaturality Q_over.X
  refine ⟨inv, ?_, ?_⟩
  · have happ : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (Pseudofunctor.StrongTrans.vcomp ass inv).app V =
          (Pseudofunctor.StrongTrans.id (tripDom (G := G) YOver.toBase).toSchPseudofunctor).app V := by
      intro V
      apply Cat.Hom.ext
      apply CategoryTheory.Functor.hext
      · intro x
        obtain ⟨h1, h2, h3⟩ := h_ass_obj V x
        exact twoFibreProductStack_obj_ext (f := sqBase) (g := YOver.toBase) V
          (twoFibreProductStack_obj_ext (f := groupBase) (g := groupBase) V h1 h2) h3
      · intro x y k
        obtain ⟨hx1, hx2, hx3⟩ := h_ass_obj V x
        obtain ⟨hy1, hy2, hy3⟩ := h_ass_obj V y
        have heqx :
            ((Pseudofunctor.StrongTrans.vcomp ass inv).app V).toFunctor.obj x =
              ((Pseudofunctor.StrongTrans.id
                (tripDom (G := G) YOver.toBase).toSchPseudofunctor).app V).toFunctor.obj x :=
          twoFibreProductStack_obj_ext (f := sqBase) (g := YOver.toBase) V
            (twoFibreProductStack_obj_ext (f := groupBase) (g := groupBase) V hx1 hx2) hx3
        have heqy :
            ((Pseudofunctor.StrongTrans.vcomp ass inv).app V).toFunctor.obj y =
              ((Pseudofunctor.StrongTrans.id
                (tripDom (G := G) YOver.toBase).toSchPseudofunctor).app V).toFunctor.obj y :=
          twoFibreProductStack_obj_ext (f := sqBase) (g := YOver.toBase) V
            (twoFibreProductStack_obj_ext (f := groupBase) (g := groupBase) V hy1 hy2) hy3
        have hdisc_heq : ∀ {A : Type u} {u u' v v' : ULift.{u + 1} (Discrete A)}
            {p : u ⟶ v} {q : u' ⟶ v'}, u = u' → v = v' → HEq p q := by
          intro A u u' v v' p q hu hv
          subst hu; subst hv
          exact heq_of_eq Discrete.hom_eq
        exact twoFibreProductStack_hom_heq (f := sqBase) (g := YOver.toBase) V heqx heqy
          (twoFibreProductStack_hom_heq (f := groupBase) (g := groupBase) V
            (twoFibreProductStack_obj_ext (f := groupBase) (g := groupBase) V hx1 hx2)
            (twoFibreProductStack_obj_ext (f := groupBase) (g := groupBase) V hy1 hy2)
            (hdisc_heq hx1 hy1) (hdisc_heq hx2 hy2))
          (h_ass_map V k)
    exact congrArg Bicategory.InducedBicategory.Hom.hom
      (cat_strongTrans_eq_of_transport
        (α := mkOn (Pseudofunctor.StrongTrans.vcomp ass inv))
        (β := mkOn (Pseudofunctor.StrongTrans.id (tripDom (G := G) YOver.toBase).toSchPseudofunctor))
        happ (strongTrans_vcomp_hasTransportNaturality ass inv h_ass_transport invTransport)
        idTripTransport)
  · have happ : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (Pseudofunctor.StrongTrans.vcomp inv ass).app V =
          (Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor).app V := by
      intro V
      apply Cat.Hom.ext
      apply CategoryTheory.Functor.hext
      · intro x
        obtain ⟨h1, h2, h3⟩ := h_ass_obj V ((inv.app V).toFunctor.obj x)
        exact twoFibreProductStack_obj_ext (f := groupBase) (g := P_over.toBase) V
          h1 (twoFibreProductStack_obj_ext (f := groupBase) (g := YOver.toBase) V h2 h3)
      · intro x y k
        obtain ⟨hx1, hx2, hx3⟩ := h_ass_obj V ((inv.app V).toFunctor.obj x)
        obtain ⟨hy1, hy2, hy3⟩ := h_ass_obj V ((inv.app V).toFunctor.obj y)
        have hdisc_heq : ∀ {A : Type u} {u u' v v' : ULift.{u + 1} (Discrete A)}
            {p : u ⟶ v} {q : u' ⟶ v'}, u = u' → v = v' → HEq p q := by
          intro A u u' v v' p q hu hv
          subst hu; subst hv
          exact heq_of_eq Discrete.hom_eq
        exact twoFibreProductStack_hom_heq (f := groupBase) (g := P_over.toBase) V
          (twoFibreProductStack_obj_ext (f := groupBase) (g := P_over.toBase) V
            hx1 (twoFibreProductStack_obj_ext (f := groupBase) (g := YOver.toBase) V hx2 hx3))
          (twoFibreProductStack_obj_ext (f := groupBase) (g := P_over.toBase) V
            hy1 (twoFibreProductStack_obj_ext (f := groupBase) (g := YOver.toBase) V hy2 hy3))
          (hdisc_heq hx1 hy1)
          (twoFibreProductStack_hom_heq (f := groupBase) (g := YOver.toBase) V
            (twoFibreProductStack_obj_ext (f := groupBase) (g := YOver.toBase) V hx2 hx3)
            (twoFibreProductStack_obj_ext (f := groupBase) (g := YOver.toBase) V hy2 hy3)
            (hdisc_heq hx2 hy2) (h_ass_map V ((inv.app V).toFunctor.map k)))
    exact congrArg Bicategory.InducedBicategory.Hom.hom
      (cat_strongTrans_eq_of_transport
        (α := mkOn (Pseudofunctor.StrongTrans.vcomp inv ass))
        (β := mkOn (Pseudofunctor.StrongTrans.id Q_over.X.toSchPseudofunctor))
        happ (strongTrans_vcomp_hasTransportNaturality inv ass invTransport h_ass_transport)
        idQTransport)

/-- For the trivial group action, the rebracketing morphism `assoc : (T ×_S T) ×_S Y ⟶ T ×_S (T ×_S Y)`
admits a strict two-sided inverse. -/
theorem trivialAction_assoc_hasInverse {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    ∃ inv : StackInGroupoids.Hom
        (groupSchemeActionProduct T.X
          (groupSchemeActionProduct T.X
            ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
              (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩)).X
        (tripDom (G := T.X) (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase),
      Pseudofunctor.StrongTrans.vcomp (trivialDmStackGroupAction T Y).assoc inv =
        Pseudofunctor.StrongTrans.id
          (tripDom (G := T.X) (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase).toSchPseudofunctor ∧
      Pseudofunctor.StrongTrans.vcomp inv (trivialDmStackGroupAction T Y).assoc =
        Pseudofunctor.StrongTrans.id
          (groupSchemeActionProduct T.X
            (groupSchemeActionProduct T.X
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
                (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩)).X.toSchPseudofunctor := by
  let YOver0 := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let YOver : StackOver S := ⟨YOver0.X, YOver0.toBase⟩
  let P_over := groupSchemeActionProduct T.X YOver
  let act := trivialDmStackGroupAction T Y
  have assocTransport : StackMorphismHasTransportNaturality (J := Scheme.fppfTopology)
      (K := ⟨(tripDom (G := T.X) YOver.toBase).toSchPseudofunctor,
        fun U => (tripDom (G := T.X) YOver.toBase).isGroupoid U.unop,
        (tripDom (G := T.X) YOver.toBase).isStack⟩)
      (L := ⟨(groupSchemeActionProduct T.X P_over).X.toSchPseudofunctor,
        fun U => (groupSchemeActionProduct T.X P_over).X.isGroupoid U.unop,
        (groupSchemeActionProduct T.X P_over).X.isStack⟩)
      (Bicategory.InducedBicategory.mkHom act.assoc) := by
    -- `act.assoc` and `act.faceDrop` are scheme-stack pullback pairs. Their second
    -- legs are `faceDrop` and `twoFiberProduct.snd`, so transport is the pullback-pair
    -- lemma applied to a projection whose naturality is an identity.
    let sq₂ : StackInGroupoids.Hom (gSq (G := T.X)) (schemeStack T.X.left) := gSqSnd
    let trip₁ : StackInGroupoids.Hom (tripDom (G := T.X) YOver.toBase) (gSq (G := T.X)) :=
      tripFst YOver.toBase
    let trip₂ : StackInGroupoids.Hom (tripDom (G := T.X) YOver.toBase) YOver.X :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (G := T.X)) YOver.toBase
    have trip₂Transport : StackMorphismHasTransportNaturality
        (J := Scheme.fppfTopology)
        (K := ⟨(tripDom (G := T.X) YOver.toBase).toSchPseudofunctor,
          fun U => (tripDom (G := T.X) YOver.toBase).isGroupoid U.unop,
          (tripDom (G := T.X) YOver.toBase).isStack⟩)
        (L := ⟨YOver.X.toSchPseudofunctor, fun U => YOver.X.isGroupoid U.unop, YOver.X.isStack⟩)
        (Bicategory.InducedBicategory.mkHom trip₂) :=
      fun _ _ => ⟨rfl, rfl⟩
    have dropTransport : StackMorphismHasTransportNaturality
        (J := Scheme.fppfTopology)
        (K := ⟨(tripDom (G := T.X) YOver.toBase).toSchPseudofunctor,
          fun U => (tripDom (G := T.X) YOver.toBase).isGroupoid U.unop,
          (tripDom (G := T.X) YOver.toBase).isStack⟩)
        (L := ⟨P_over.X.toSchPseudofunctor, fun U => P_over.X.isGroupoid U.unop, P_over.X.isStack⟩)
        (Bicategory.InducedBicategory.mkHom act.faceDrop) :=
      schemeStackPullbackPair_hasTransportNaturality
        (Pseudofunctor.StrongTrans.vcomp trip₁ sq₂) trip₂ _ trip₂Transport
    apply schemeStackPullbackPair_hasTransportNaturality
    exact dropTransport
  exact assoc_hasInverse_abstract T.X YOver act.assoc
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ {x y} k => HEq.rfl) assocTransport

/-- `dmModulePullback act.assoc` is an equivalence of categories. -/
theorem trivialAction_assoc_isEquivalence {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    (dmModulePullback (trivialDmStackGroupAction T Y).assoc
      (groupSchemeActionProduct_isDeligneMumford T
        (groupSchemeActionProduct T.X
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
            (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩)
        (groupSchemeActionProduct_isDeligneMumford T
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
            (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY))
      (groupSchemeActionTriple_isDeligneMumford T
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).IsEquivalence := by
  let YOver0 := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let YOver : StackOver S := ⟨YOver0.X, YOver0.toBase⟩
  let P_over := groupSchemeActionProduct T.X YOver
  let hP := groupSchemeActionProduct_isDeligneMumford T YOver hY
  let hQ := groupSchemeActionProduct_isDeligneMumford T P_over hP
  let hR := groupSchemeActionTriple_isDeligneMumford T YOver0 hY
  let act := trivialDmStackGroupAction T Y
  obtain ⟨inv, hlr, hrl⟩ := trivialAction_assoc_hasInverse T Y
  let F := dmModulePullback act.assoc hQ hR
  let G := dmModulePullback inv hR hQ
  let unitIso : 𝟭 _ ≅ F ⋙ G :=
    (dmModulePullbackId hQ).symm ≪≫
      dmModulePullbackCongr hQ hQ hrl.symm ≪≫
      (dmModulePullbackComp inv act.assoc hQ hR hQ).symm
  let counitIso : G ⋙ F ≅ 𝟭 _ :=
    dmModulePullbackComp act.assoc inv hR hQ hR ≪≫
      dmModulePullbackCongr hR hR hlr ≪≫
      dmModulePullbackId hR
  exact (CategoryTheory.Equivalence.mk F G unitIso counitIso).isEquivalence_functor

/-- Scalar multiplication by `σ : 𝟙_C ⟶ 𝟙_C` is natural in every morphism `f : A ⟶ B`. -/
private theorem scalarMul_natural {C : Type*} [Category C] [MonoidalCategory C]
    {σ : 𝟙_ C ⟶ 𝟙_ C} {A B : C} (f : A ⟶ B) :
    ((λ_ A).inv ≫ (σ ▷ A) ≫ (λ_ A).hom) ≫ f =
      f ≫ ((λ_ B).inv ≫ (σ ▷ B) ≫ (λ_ B).hom) := by
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← Category.assoc (σ ▷ A), ← whisker_exchange, Category.assoc]
  rw [← Category.assoc (λ_ A).inv, ← leftUnitor_inv_naturality, Category.assoc]

/-- Scalar multiplication is multiplicative in the scalar endomorphism. -/
private theorem scalarMul_comp {C : Type*} [Category C] [MonoidalCategory C]
    (σ₁ σ₂ : 𝟙_ C ⟶ 𝟙_ C) (A : C) :
    (λ_ A).inv ≫ ((σ₁ ≫ σ₂) ▷ A) ≫ (λ_ A).hom =
      ((λ_ A).inv ≫ (σ₁ ▷ A) ≫ (λ_ A).hom) ≫
        ((λ_ A).inv ≫ (σ₂ ▷ A) ≫ (λ_ A).hom) := by
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

open scoped Classical in
/-- Composing the `μ`-th basis inclusion with the `ψ`-th coordinate projection gives Kronecker delta. -/
private theorem groupAlgebraCoordIncl_apply {X : StackInGroupoids.{u}} (r : ℕ)
    (H : DifferentialStackModules X)
    (μ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r μ ▷ H)) ≫ groupAlgebraCoordApply r H ψ =
      if μ = ψ then 𝟙 H else 0 := by
  let : MonoidalPreadditive (DifferentialStackModules X) :=
    TauCeti.SheafOfModules.monoidalPreadditive (structureSheafCommRing X.toSchPseudofunctor)
  rw [groupAlgebraCoordApply_def, Category.assoc,
    ← Category.assoc (groupAlgebraCoordIncl X r μ ▷ H), ← comp_whiskerRight,
    groupAlgebraCoordIncl_def, groupAlgebraCoordProj_def, Limits.Sigma.ι_π]
  by_cases h : μ = ψ
  · subst h
    simp
  · have hne : (ULift.up.{u + 1} μ : ULift.{u + 1} _) ≠ ULift.up.{u + 1} ψ := by
      intro heq
      exact h (congrArg ULift.down heq)
    simp [h, hne]

/-- Universal property of the pulled-back coproduct `q^* (𝒪_X[Λ] ⊗ H)`: two morphisms out of it
agree if they agree after precomposing with every `q^* (in_μ)`. -/
private theorem pulledBack_groupAlgebra_tensor_hom_ext {P X : StackInGroupoids.{u}} (r : ℕ)
    (q : StackInGroupoids.Hom P X) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (H : DifferentialStackModules X)
    {W : DifferentialStackModules P}
    {f₁ f₂ : (dmModulePullback q hX hP).obj (groupAlgebraSheaf X r ⊗ H) ⟶ W}
    (h : ∀ μ : TauCeti.SplitTorus.characterGroup (Fin r),
      (dmModulePullback q hX hP).map ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r μ ▷ H)) ≫ f₁ =
      (dmModulePullback q hX hP).map ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r μ ▷ H)) ≫ f₂) :
    f₁ = f₂ := by
  let Lq := dmModulePullback q hX hP
  let : MonoidalClosed (DifferentialStackModules X) :=
    TauCeti.SheafOfModules.monoidalClosed (structureSheafCommRing X.toSchPseudofunctor)
  let eRightLeft : tensorRight H ≅ tensorLeft H :=
    NatIso.ofComponents (fun A => β_ A H) (fun g => BraidedCategory.braiding_naturality_left g H)
  have : PreservesColimitsOfSize.{u + 1, u + 1} (tensorLeft H) :=
    (ihom.adjunction H).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u + 1, u + 1} (tensorRight H) :=
    Limits.preservesColimits_of_natIso eRightLeft.symm
  have : PreservesColimitsOfSize.{u + 1, u + 1} Lq :=
    (dmModulePullbackAdj q hX hP).leftAdjoint_preservesColimits
  let F := tensorRight H ⋙ Lq
  let hc := isColimitOfPreserves F
    (SheafOfModules.isColimitFreeCofan
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      (ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))))
  apply hc.hom_ext
  intro i
  have hi := h i.as.down
  simp only [Functor.map_comp, Category.assoc] at hi
  rw [groupAlgebraCoordIncl_def] at hi
  exact (cancel_epi (Lq.map (λ_ H).inv)).mp hi

/-- Purely categorical cocycle inversion for three automorphisms conjugated by isomorphisms. -/
private theorem abstract_iso_cocycle_conj {C : Type*} [Category C]
    {Z Mq Bq MObj BObj RObj : C}
    (hmq : Mq = Z) (hmul : Mq = Bq) (hbq : Bq = Z)
    (cm : MObj ≅ Mq) (cb : BObj ≅ Bq) (cr : RObj ≅ Z)
    (αm : MObj ≅ MObj) (αb : BObj ≅ BObj) (αr : RObj ≅ RObj)
    (h : cm.inv ≫ αm.inv ≫ cm.hom ≫ eqToHom hmq =
      (eqToHom hmul ≫ cb.inv ≫ αb.inv ≫ cb.hom) ≫ eqToHom hbq ≫ (cr.inv ≫ αr.inv ≫ cr.hom)) :
    cr.hom ≫ eqToHom hmq.symm ≫ cm.inv ≫ αm.hom ≫ cm.hom ≫ eqToHom hmq ≫ cr.inv =
      αr.hom ≫ (cr.hom ≫ eqToHom hbq.symm ≫ cb.inv ≫ αb.hom ≫ cb.hom ≫ eqToHom hbq ≫ cr.inv) := by
  subst hmq; subst hmul
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  have hsymm : (cm.symm ≪≫ αm ≪≫ cm).inv = ((cr.symm ≪≫ αr ≪≫ cr) ≪≫ (cb.symm ≪≫ αb ≪≫ cb)).inv := by
    simpa [Category.assoc] using h
  have hhom : cm.inv ≫ αm.hom ≫ cm.hom =
      (cr.inv ≫ αr.hom ≫ cr.hom) ≫ (cb.inv ≫ αb.hom ≫ cb.hom) := by
    simpa [Category.assoc] using congrArg Iso.hom (Iso.ext_inv hsymm)
  have hconj := congrArg (fun f => cr.hom ≫ f ≫ cr.inv) hhom
  simpa [Category.assoc] using hconj

/-- Purely categorical indexed inversion of the expanded two-term cocycle law for a trivial
action (`a = q`), with zero stack or sheaf unfolding. -/
private theorem abstract_trivial_cocycle_indexed
    {I J : Type*} {C D : Type*} [Category C] [Category D]
    (F : J → C) (G : I → D)
    (Lm Lb Lr : D ⥤ C)
    (c_m c_b c_r : I → J)
    (a q : I) (h_smul : a = q)
    (hmq : c_m q = c_r q) (hmul : c_m a = c_b a) (hbq : c_b q = c_r a)
    (cm : ∀ i, Lm.obj (G i) ≅ F (c_m i))
    (cb : ∀ i, Lb.obj (G i) ≅ F (c_b i))
    (cr : ∀ i, Lr.obj (G i) ≅ F (c_r i))
    (lin : G q ≅ G a)
    (hexp :
      (cm a).inv ≫ Lm.map lin.inv ≫ (cm q).hom ≫ eqToHom (congrArg F hmq) =
      (eqToHom (congrArg F hmul) ≫ (cb a).inv ≫ Lb.map lin.inv ≫ (cb q).hom) ≫
        eqToHom (congrArg F hbq) ≫
        ((cr a).inv ≫ Lr.map lin.inv ≫ (cr q).hom)) :
    (cr q).hom ≫ eqToHom (congrArg F hmq.symm) ≫ (cm q).inv ≫
      Lm.map (lin.hom ≫ eqToHom (congrArg G h_smul)) ≫ (cm q).hom ≫
      eqToHom (congrArg F hmq) ≫ (cr q).inv =
    Lr.map (lin.hom ≫ eqToHom (congrArg G h_smul)) ≫
      ((cr q).hom ≫ eqToHom (congrArg F (hbq.trans (congrArg c_r h_smul)).symm) ≫
        (cb q).inv ≫ Lb.map (lin.hom ≫ eqToHom (congrArg G h_smul)) ≫ (cb q).hom ≫
        eqToHom (congrArg F (hbq.trans (congrArg c_r h_smul))) ≫ (cr q).inv) := by
  subst h_smul
  simp only [eqToHom_refl, Category.comp_id] at hexp ⊢
  exact abstract_iso_cocycle_conj
    (congrArg F hmq) (congrArg F hmul) (congrArg F hbq)
    (cm a) (cb a) (cr a) (Lm.mapIso lin) (Lb.mapIso lin) (Lr.mapIso lin) hexp

set_option backward.isDefEq.respectTransparency true in
/-- The forward leg of a pullback-composition isomorphism, written as `hom`, `eqToHom`, and `inv`. -/
private theorem compTrans_hom_app
    {X P R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (u v : StackInGroupoids.Hom R P) (q : StackInGroupoids.Hom P X)
    (huv : Pseudofunctor.StrongTrans.vcomp u q = Pseudofunctor.StrongTrans.vcomp v q)
    (H : DifferentialStackModules X) :
    (dmModulePullbackComp v q hR hP hX ≪≫
        dmModulePullbackCongr hX hR huv.symm ≪≫
        (dmModulePullbackComp u q hR hP hX).symm).hom.app H =
      ((dmModulePullbackComp v q hR hP hX).app H).hom ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) huv.symm) ≫
        ((dmModulePullbackComp u q hR hP hX).app H).inv := by
  rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    dmModulePullbackCongr_hom_app]
  simp only [Iso.app_hom, Iso.app_inv, Iso.symm_hom]

/-- The inverse leg of a pullback-composition isomorphism, written as `hom`, `eqToHom`, and `inv`. -/
private theorem compTrans_inv_app
    {X P R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (u v : StackInGroupoids.Hom R P) (q : StackInGroupoids.Hom P X)
    (huv : Pseudofunctor.StrongTrans.vcomp u q = Pseudofunctor.StrongTrans.vcomp v q)
    (H : DifferentialStackModules X) :
    (dmModulePullbackComp v q hR hP hX ≪≫
        dmModulePullbackCongr hX hR huv.symm ≪≫
        (dmModulePullbackComp u q hR hP hX).symm).inv.app H =
      ((dmModulePullbackComp u q hR hP hX).app H).hom ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) huv) ≫
        ((dmModulePullbackComp v q hR hP hX).app H).inv := by
  rw [Iso.trans_inv, Iso.trans_inv, NatTrans.comp_app, NatTrans.comp_app]
  have hinv : (dmModulePullbackCongr hX hR huv.symm).inv.app H =
      eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) huv) := by
    rw [← cancel_mono ((dmModulePullbackCongr hX hR huv.symm).hom.app H),
      Iso.inv_hom_id_app, dmModulePullbackCongr_hom_app, eqToHom_trans, eqToHom_refl]
  rw [hinv]
  simp only [Iso.app_hom, Iso.app_inv, Iso.symm_inv, Category.assoc]

/-- Conjugation by a pullback-composition isomorphism, flattened to `hom`, `eqToHom`, and `inv`. -/
private theorem compTrans_conj
    {X P R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (u v : StackInGroupoids.Hom R P) (q : StackInGroupoids.Hom P X)
    (huv : Pseudofunctor.StrongTrans.vcomp u q = Pseudofunctor.StrongTrans.vcomp v q)
    (H : DifferentialStackModules X)
    (f : (dmModulePullback q hX hP).obj H ⟶ (dmModulePullback q hX hP).obj H) :
    (dmModulePullbackComp v q hR hP hX ≪≫
        dmModulePullbackCongr hX hR huv.symm ≪≫
        (dmModulePullbackComp u q hR hP hX).symm).hom.app H ≫
      (dmModulePullback u hP hR).map f ≫
      (dmModulePullbackComp v q hR hP hX ≪≫
        dmModulePullbackCongr hX hR huv.symm ≪≫
        (dmModulePullbackComp u q hR hP hX).symm).inv.app H =
      ((dmModulePullbackComp v q hR hP hX).app H).hom ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) huv.symm) ≫
        ((dmModulePullbackComp u q hR hP hX).app H).inv ≫
        (dmModulePullback u hP hR).map f ≫
        ((dmModulePullbackComp u q hR hP hX).app H).hom ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) huv) ≫
        ((dmModulePullbackComp v q hR hP hX).app H).inv := by
  rw [compTrans_hom_app hX hP hR u v q huv H, compTrans_inv_app hX hP hR u v q huv H]
  simp only [Category.assoc]

open scoped Classical in
/-- Weight-`ψ` equivariance of the projection-formula projector `P ψ` for an endomorphism `α` of
`q^* H` satisfying the transported cocycle law, completely abstracted over generic
`StackInGroupoids` and `StackProjectionFormulaData`. -/
theorem torusWeight_projector_equivariance_abstract
    {X P Q R : StackInGroupoids.{u}} (r : ℕ)
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (hQ : IsDeligneMumford Q) (hR : IsDeligneMumford R)
    (q : StackInGroupoids.Hom P X) (q₂ : StackInGroupoids.Hom Q P)
    (m b rr : StackInGroupoids.Hom R P) (ass : StackInGroupoids.Hom R Q)
    (hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp rr q)
    (hbq : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr q)
    (h_ass_q2 : Pseudofunctor.StrongTrans.vcomp ass q₂ = rr)
    (h_ass_equiv : (dmModulePullback ass hQ hR).IsEquivalence)
    (pf₁ : StackProjectionFormulaData q hX hP (groupAlgebraSheaf X r))
    (pf₂ : StackProjectionFormulaData q₂ hP hQ (groupAlgebraSheaf P r))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (hLH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))
      ((dmModulePullback q hX hP).obj H))
    (sc₁ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules P) ⟶ 𝟙_ (DifferentialStackModules P)))
    (sc₂ : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules Q) ⟶ 𝟙_ (DifferentialStackModules Q)))
    (scR scR_m scR_r : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules R) ⟶ 𝟙_ (DifferentialStackModules R)))
    (hmon₁ : ∀ μ : TauCeti.SplitTorus.characterGroup (Fin r),
      (λ_ H).inv ≫ (groupAlgebraCoordIncl X r μ ▷ H) ≫ (pf₁.moduleProjectionIso H hH).inv =
        (dmModulePullbackAdj q hX hP).homEquiv H ((dmModulePullback q hX hP).obj H)
          ((λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
            (sc₁ μ ▷ (dmModulePullback q hX hP).obj H) ≫
            (λ_ ((dmModulePullback q hX hP).obj H)).hom))
    (hmon₂ : ∀ μ : TauCeti.SplitTorus.characterGroup (Fin r),
      (λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
        (groupAlgebraCoordIncl P r μ ▷ (dmModulePullback q hX hP).obj H) ≫
        (pf₂.moduleProjectionIso ((dmModulePullback q hX hP).obj H) hLH).inv =
        (dmModulePullbackAdj q₂ hP hQ).homEquiv ((dmModulePullback q hX hP).obj H)
          ((dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H))
          ((λ_ ((dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H))).inv ≫
            (sc₂ μ ▷ (dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H)) ≫
            (λ_ ((dmModulePullback q₂ hP hQ).obj ((dmModulePullback q hX hP).obj H))).hom))
    (h_ass_sc : ∀ μ (A : DifferentialStackModules Q),
      (dmModulePullback ass hQ hR).map ((λ_ A).inv ≫ (sc₂ μ ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback ass hQ hR).obj A)).inv ≫
          (scR μ ▷ (dmModulePullback ass hQ hR).obj A) ≫
          (λ_ ((dmModulePullback ass hQ hR).obj A)).hom)
    (h_b_sc : ∀ μ (A : DifferentialStackModules P),
      (dmModulePullback b hP hR).map ((λ_ A).inv ≫ (sc₁ μ ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback b hP hR).obj A)).inv ≫
          (scR μ ▷ (dmModulePullback b hP hR).obj A) ≫
          (λ_ ((dmModulePullback b hP hR).obj A)).hom)
    (h_m_sc : ∀ μ (A : DifferentialStackModules P),
      (dmModulePullback m hP hR).map ((λ_ A).inv ≫ (sc₁ μ ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback m hP hR).obj A)).inv ≫
          (scR_m μ ▷ (dmModulePullback m hP hR).obj A) ≫
          (λ_ ((dmModulePullback m hP hR).obj A)).hom)
    (h_r_sc : ∀ μ (A : DifferentialStackModules P),
      (dmModulePullback rr hP hR).map ((λ_ A).inv ≫ (sc₁ μ ▷ A) ≫ (λ_ A).hom) =
        (λ_ ((dmModulePullback rr hP hR).obj A)).inv ≫
          (scR_r μ ▷ (dmModulePullback rr hP hR).obj A) ≫
          (λ_ ((dmModulePullback rr hP hR).obj A)).hom)
    (h_sc_mul : ∀ μ, scR_m μ = scR_r μ ≫ scR μ)
    (α : (dmModulePullback q hX hP).obj H ⟶ (dmModulePullback q hX hP).obj H)
    (hcoc :
      (dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hmq.symm ≪≫
          (dmModulePullbackComp m q hR hP hX).symm).hom.app H ≫
        (dmModulePullback m hP hR).map α ≫
        (dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hmq.symm ≪≫
          (dmModulePullbackComp m q hR hP hX).symm).inv.app H =
      (dmModulePullback rr hP hR).map α ≫
        ((dmModulePullbackComp rr q hR hP hX ≪≫
            dmModulePullbackCongr hX hR hbq.symm ≪≫
            (dmModulePullbackComp b q hR hP hX).symm).hom.app H ≫
          (dmModulePullback b hP hR).map α ≫
          (dmModulePullbackComp rr q hR hP hX ≪≫
            dmModulePullbackCongr hX hR hbq.symm ≪≫
            (dmModulePullbackComp b q hR hP hX).symm).inv.app H))
    (ψ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    α ≫ (dmModulePullback q hX hP).map
        (dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH α ψ) =
      (dmModulePullback q hX hP).map
        (dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH α ψ) ≫
        ((λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
          (sc₁ ψ ▷ (dmModulePullback q hX hP).obj H) ≫
          (λ_ ((dmModulePullback q hX hP).obj H)).hom) := by
  let Lq := dmModulePullback q hX hP
  let Lq₂ := dmModulePullback q₂ hP hQ
  let Lm := dmModulePullback m hP hR
  let Lr := dmModulePullback rr hP hR
  let Lb := dmModulePullback b hP hR
  let La := dmModulePullback ass hQ hR
  let D₁ := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism q hX hP)
  let D₂ := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism q₂ hP hQ)
  let a₁ : Lq ⊣ D₁ := dmModulePullbackAdj q hX hP
  let a₂ : Lq₂ ⊣ D₂ := dmModulePullbackAdj q₂ hP hQ
  let e₁ : D₁.obj (Lq.obj H) ≅ groupAlgebraSheaf X r ⊗ H := pf₁.moduleProjectionIso H hH
  let e₂ : D₂.obj (Lq₂.obj (Lq.obj H)) ≅ groupAlgebraSheaf P r ⊗ Lq.obj H :=
    pf₂.moduleProjectionIso (Lq.obj H) hLH
  let δ : H ⟶ groupAlgebraSheaf X r ⊗ H :=
    dmModuleCoactionOfProjFormula r q hX hP pf₁ H hH α
  let evH : Lq.obj (groupAlgebraSheaf X r ⊗ H) ⟶ Lq.obj H :=
    Lq.map e₁.inv ≫ a₁.counit.app (Lq.obj H)
  have hα_fac : α = Lq.map δ ≫ evH := by
    dsimp only [δ, evH]
    rw [dmModuleCoactionOfProjFormula_def, dmModuleCoaction_def, Functor.map_comp,
      Category.assoc, ← Category.assoc (Lq.map e₁.hom), ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact ((a₁.homEquiv H (Lq.obj H)).symm_apply_apply α).symm
  have hevH_in : ∀ μ : TauCeti.SplitTorus.characterGroup (Fin r),
      Lq.map ((λ_ H).inv ≫ (groupAlgebraCoordIncl X r μ ▷ H)) ≫ evH =
        (λ_ (Lq.obj H)).inv ≫ (sc₁ μ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom := by
    intro μ
    have h1 := congrArg (a₁.homEquiv H (Lq.obj H)).symm (hmon₁ μ)
    rw [Equiv.symm_apply_apply] at h1
    simpa only [evH, Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc] using h1
  let θm : Lq ⋙ Lr ≅ Lq ⋙ Lm :=
    dmModulePullbackComp rr q hR hP hX ≪≫
      dmModulePullbackCongr hX hR hmq.symm ≪≫
      (dmModulePullbackComp m q hR hP hX).symm
  let θb : Lq ⋙ Lr ≅ Lq ⋙ Lb :=
    dmModulePullbackComp rr q hR hP hX ≪≫
      dmModulePullbackCongr hX hR hbq.symm ≪≫
      (dmModulePullbackComp b q hR hP hX).symm
  let Tm : ∀ {A B : DifferentialStackModules X},
      (Lq.obj A ⟶ Lq.obj B) → (Lr.obj (Lq.obj A) ⟶ Lr.obj (Lq.obj B)) :=
    fun {A B} f => θm.hom.app A ≫ Lm.map f ≫ θm.inv.app B
  let Tb : ∀ {A B : DifferentialStackModules X},
      (Lq.obj A ⟶ Lq.obj B) → (Lr.obj (Lq.obj A) ⟶ Lr.obj (Lq.obj B)) :=
    fun {A B} f => θb.hom.app A ≫ Lb.map f ≫ θb.inv.app B
  have hTm_comp : ∀ {A B D : DifferentialStackModules X}
      (f : Lq.obj A ⟶ Lq.obj B) (g : Lq.obj B ⟶ Lq.obj D),
      Tm (f ≫ g) = Tm f ≫ Tm g := by
    intro A B D f g
    simp only [Tm, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  have hTb_comp : ∀ {A B D : DifferentialStackModules X}
      (f : Lq.obj A ⟶ Lq.obj B) (g : Lq.obj B ⟶ Lq.obj D),
      Tb (f ≫ g) = Tb f ≫ Tb g := by
    intro A B D f g
    simp only [Tb, Functor.map_comp, Category.assoc, Iso.inv_hom_id_app_assoc]
  have hTm_map : ∀ {A B : DifferentialStackModules X} (w : A ⟶ B),
      Tm (Lq.map w) = Lr.map (Lq.map w) := by
    intro A B w
    dsimp only [Tm]
    have hnat : Lr.map (Lq.map w) ≫ θm.hom.app B = θm.hom.app A ≫ Lm.map (Lq.map w) :=
      θm.hom.naturality w
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
    simp only [Functor.comp_obj, Category.comp_id]
  have hTb_map : ∀ {A B : DifferentialStackModules X} (w : A ⟶ B),
      Tb (Lq.map w) = Lr.map (Lq.map w) := by
    intro A B w
    dsimp only [Tb]
    have hnat : Lr.map (Lq.map w) ≫ θb.hom.app B = θb.hom.app A ≫ Lb.map (Lq.map w) :=
      θb.hom.naturality w
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app]
    simp only [Functor.comp_obj, Category.comp_id]
  have : La.IsEquivalence := h_ass_equiv
  let er : Lq₂ ⋙ La ≅ Lr :=
    dmModulePullbackComp ass q₂ hR hQ hP ≪≫ dmModulePullbackCongr hP hR h_ass_q2
  let extractR : ∀ {A : DifferentialStackModules P},
      (Lr.obj A ⟶ Lr.obj (Lq.obj H)) → (A ⟶ D₂.obj (Lq₂.obj (Lq.obj H))) :=
    fun {A} f => a₂.homEquiv A (Lq₂.obj (Lq.obj H))
      (La.preimage (er.hom.app A ≫ f ≫ er.inv.app (Lq.obj H)))
  let extR : ∀ {A : DifferentialStackModules P},
      (Lr.obj A ⟶ Lr.obj (Lq.obj H)) → (A ⟶ Lq.obj H) :=
    fun f => extractR f ≫ e₂.hom ≫ groupAlgebraCoordApply r (Lq.obj H) ψ
  have hextR_precomp : ∀ {A' A : DifferentialStackModules P}
      (w : A' ⟶ A) (f : Lr.obj A ⟶ Lr.obj (Lq.obj H)),
      extR (Lr.map w ≫ f) = w ≫ extR f := by
    intro A' A w f
    dsimp only [extR, extractR]
    have hpre : La.preimage (er.hom.app A' ≫ (Lr.map w ≫ f) ≫ er.inv.app (Lq.obj H)) =
        Lq₂.map w ≫ La.preimage (er.hom.app A ≫ f ≫ er.inv.app (Lq.obj H)) := by
      apply La.map_injective
      rw [La.map_comp, La.map_preimage, La.map_preimage]
      have hnat : La.map (Lq₂.map w) ≫ er.hom.app A = er.hom.app A' ≫ Lr.map w :=
        er.hom.naturality w
      simp only [← Category.assoc, ← hnat]
    rw [hpre, Adjunction.homEquiv_naturality_left, Category.assoc]
  have hextR_mono : ∀ μ : TauCeti.SplitTorus.characterGroup (Fin r),
      extR ((λ_ (Lr.obj (Lq.obj H))).inv ≫ (scR μ ▷ Lr.obj (Lq.obj H)) ≫
          (λ_ (Lr.obj (Lq.obj H))).hom) =
        if μ = ψ then 𝟙 (Lq.obj H) else 0 := by
    intro μ
    dsimp only [extR, extractR]
    have hpre : La.preimage
        (er.hom.app (Lq.obj H) ≫
          ((λ_ (Lr.obj (Lq.obj H))).inv ≫ (scR μ ▷ Lr.obj (Lq.obj H)) ≫
            (λ_ (Lr.obj (Lq.obj H))).hom) ≫
          er.inv.app (Lq.obj H)) =
        (λ_ (Lq₂.obj (Lq.obj H))).inv ≫ (sc₂ μ ▷ Lq₂.obj (Lq.obj H)) ≫
          (λ_ (Lq₂.obj (Lq.obj H))).hom := by
      apply La.map_injective
      rw [La.map_preimage, h_ass_sc μ (Lq₂.obj (Lq.obj H))]
      have hsc_er := scalarMul_natural (σ := scR μ)
        (show La.obj (Lq₂.obj (Lq.obj H)) ⟶ Lr.obj (Lq.obj H) from er.hom.app (Lq.obj H))
      rw [← Category.assoc (er.hom.app (Lq.obj H)), ← hsc_er,
        Category.assoc, Iso.hom_inv_id_app]
      simp only [Functor.comp_obj, Category.comp_id]
      rfl
    rw [hpre]
    dsimp only [a₂, e₂, Lq, Lq₂]
    rw [← hmon₂ μ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc ((λ_ ((dmModulePullback q hX hP).obj H)).inv)]
    exact groupAlgebraCoordIncl_apply r ((dmModulePullback q hX hP).obj H) μ ψ
  have hClaimA : extR (Tb evH) = Lq.map (groupAlgebraCoordApply r H ψ) := by
    apply pulledBack_groupAlgebra_tensor_hom_ext r q hX hP H
    intro μ
    rw [← hextR_precomp, ← hTb_map, ← hTb_comp, hevH_in μ]
    have hTb_sc : Tb ((λ_ (Lq.obj H)).inv ≫ (sc₁ μ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom) =
        (λ_ (Lr.obj (Lq.obj H))).inv ≫ (scR μ ▷ Lr.obj (Lq.obj H)) ≫
          (λ_ (Lr.obj (Lq.obj H))).hom := by
      dsimp only [Tb]
      rw [h_b_sc μ (Lq.obj H)]
      have hsc_b := scalarMul_natural (σ := scR μ)
        (show Lr.obj (Lq.obj H) ⟶ Lb.obj (Lq.obj H) from θb.hom.app H)
      rw [← Category.assoc (θb.hom.app H), ← hsc_b, Category.assoc, Iso.hom_inv_id_app]
      simp only [Functor.comp_obj, Category.comp_id]
    rw [hTb_sc, hextR_mono μ]
    dsimp only [Lq]
    rw [← Functor.map_comp, groupAlgebraCoordIncl_apply r H μ ψ]
    have : (dmModulePullback q hX hP).IsLeftAdjoint :=
      (dmModulePullbackAdj q hX hP).isLeftAdjoint
    split_ifs <;> simp
  have hClaimB : extR (Tm evH) =
      Lq.map (groupAlgebraCoordApply r H ψ) ≫
        ((λ_ (Lq.obj H)).inv ≫ (sc₁ ψ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom) := by
    apply pulledBack_groupAlgebra_tensor_hom_ext r q hX hP H
    intro μ
    rw [← hextR_precomp, ← hTm_map, ← hTm_comp, hevH_in μ]
    have hTm_sc : Tm ((λ_ (Lq.obj H)).inv ≫ (sc₁ μ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom) =
        Lr.map ((λ_ (Lq.obj H)).inv ≫ (sc₁ μ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom) ≫
        ((λ_ (Lr.obj (Lq.obj H))).inv ≫ (scR μ ▷ Lr.obj (Lq.obj H)) ≫
          (λ_ (Lr.obj (Lq.obj H))).hom) := by
      dsimp only [Tm]
      rw [h_m_sc μ (Lq.obj H)]
      have hsc_m := scalarMul_natural (σ := scR_m μ)
        (show Lr.obj (Lq.obj H) ⟶ Lm.obj (Lq.obj H) from θm.hom.app H)
      rw [← Category.assoc (θm.hom.app H), ← hsc_m, Category.assoc, Iso.hom_inv_id_app]
      simp only [Functor.comp_obj, Category.comp_id]
      rw [h_sc_mul μ, scalarMul_comp, ← h_r_sc μ (Lq.obj H)]
    rw [hTm_sc, hextR_precomp, hextR_mono μ]
    dsimp only [Lq]
    rw [← Category.assoc ((dmModulePullback q hX hP).map _),
      ← Functor.map_comp, groupAlgebraCoordIncl_apply r H μ ψ]
    have : (dmModulePullback q hX hP).IsLeftAdjoint :=
      (dmModulePullbackAdj q hX hP).isLeftAdjoint
    split_ifs with h
    · subst h; simp
    · simp
  have hP_def : dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH α ψ =
      δ ≫ groupAlgebraCoordApply r H ψ := by
    dsimp only [δ]
    rw [dmModuleWeightProjectorOfProjFormula_def]
  have hstep := congrArg extR hcoc
  have hlhs : extR (Tm α) =
      Lq.map (dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH α ψ) ≫
        ((λ_ (Lq.obj H)).inv ≫ (sc₁ ψ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom) := by
    calc
      extR (Tm α) = extR (Tm (Lq.map δ ≫ evH)) := congrArg (fun f => extR (Tm f)) hα_fac
      _ = Lq.map (δ ≫ groupAlgebraCoordApply r H ψ) ≫
            ((λ_ (Lq.obj H)).inv ≫ (sc₁ ψ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom) := by
          rw [hTm_comp, hTm_map, hextR_precomp, hClaimB, ← Category.assoc, ← Functor.map_comp]
      _ = Lq.map (dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH α ψ) ≫
            ((λ_ (Lq.obj H)).inv ≫ (sc₁ ψ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom) := by
          rw [hP_def]
  have hrhs : extR (Lr.map α ≫ Tb α) =
      α ≫ Lq.map (dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH α ψ) := by
    calc
      extR (Lr.map α ≫ Tb α) = α ≫ extR (Tb α) := hextR_precomp α (Tb α)
      _ = α ≫ extR (Tb (Lq.map δ ≫ evH)) := congrArg (fun f => α ≫ extR (Tb f)) hα_fac
      _ = α ≫ Lq.map (δ ≫ groupAlgebraCoordApply r H ψ) := by
          rw [hTb_comp, hTb_map, hextR_precomp, hClaimA, ← Functor.map_comp]
      _ = α ≫ Lq.map (dmModuleWeightProjectorOfProjFormula r q hX hP pf₁ H hH α ψ) := by
          rw [hP_def]
  exact hrhs.symm.trans (hstep.symm.trans hlhs)

open scoped Classical in
/-- Orthogonality of the projection-formula weight projectors follows from weight-`ψ` equivariance
of `P ψ`, completely abstracted over generic `StackInGroupoids` and `StackProjectionFormulaData`. -/
theorem projFormula_orthogonality_of_equivariance
    {P X : StackInGroupoids.{u}} (r : ℕ)
    (q : StackInGroupoids.Hom P X) (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (pf : StackProjectionFormulaData q hX hP (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (sc : TauCeti.SplitTorus.characterGroup (Fin r) →
      (𝟙_ (DifferentialStackModules P) ⟶ 𝟙_ (DifferentialStackModules P)))
    (hmon : ∀ μ : TauCeti.SplitTorus.characterGroup (Fin r),
      (λ_ H).inv ≫ (groupAlgebraCoordIncl X r μ ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
        (dmModulePullbackAdj q hX hP).homEquiv H ((dmModulePullback q hX hP).obj H)
          ((λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
            (sc μ ▷ (dmModulePullback q hX hP).obj H) ≫
            (λ_ ((dmModulePullback q hX hP).obj H)).hom))
    (α : (dmModulePullback q hX hP).obj H ⟶ (dmModulePullback q hX hP).obj H)
    (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r))
    (heq_proj :
      α ≫ (dmModulePullback q hX hP).map
          (dmModuleWeightProjectorOfProjFormula r q hX hP pf H hH α ψ) =
      (dmModulePullback q hX hP).map
          (dmModuleWeightProjectorOfProjFormula r q hX hP pf H hH α ψ) ≫
        ((λ_ ((dmModulePullback q hX hP).obj H)).inv ≫
          (sc ψ ▷ (dmModulePullback q hX hP).obj H) ≫
          (λ_ ((dmModulePullback q hX hP).obj H)).hom)) :
    dmModuleWeightProjectorOfProjFormula r q hX hP pf H hH α χ ≫
      dmModuleWeightProjectorOfProjFormula r q hX hP pf H hH α ψ =
      if ψ = χ then
        dmModuleWeightProjectorOfProjFormula r q hX hP pf H hH α χ
      else 0 := by
  let Lq := dmModulePullback q hX hP
  let D₁ := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism q hX hP)
  let a₁ : Lq ⊣ D₁ := dmModulePullbackAdj q hX hP
  let e₁ : D₁.obj (Lq.obj H) ≅ groupAlgebraSheaf X r ⊗ H := pf.moduleProjectionIso H hH
  let Pproj := dmModuleWeightProjectorOfProjFormula r q hX hP pf H hH α
  have hfinal := congrArg
    (fun f => a₁.homEquiv H (Lq.obj H) f ≫ e₁.hom ≫ groupAlgebraCoordApply r H χ) heq_proj
  have hfinal_lhs :
      a₁.homEquiv H (Lq.obj H) (α ≫ Lq.map (Pproj ψ)) ≫ e₁.hom ≫ groupAlgebraCoordApply r H χ =
        Pproj χ ≫ Pproj ψ := by
    rw [Adjunction.homEquiv_naturality_right, Category.assoc,
      ← Category.assoc (D₁.map (Lq.map (Pproj ψ))), pf.moduleProjectionIso_natural hH hH (Pproj ψ),
      Category.assoc]
    have hcomm : (𝟙 (groupAlgebraSheaf X r) ⊗ₘ Pproj ψ) ≫ groupAlgebraCoordApply r H χ =
        groupAlgebraCoordApply r H χ ≫ Pproj ψ := by
      rw [groupAlgebraCoordApply_def, MonoidalCategory.id_tensorHom, Category.assoc,
        ← Category.assoc (groupAlgebraSheaf X r ◁ Pproj ψ), whisker_exchange,
        Category.assoc]
      have hunit :
          SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ◁
              Pproj ψ ≫ (λ_ H).hom =
            (λ_ H).hom ≫ Pproj ψ := by
        simpa [TauCeti.SheafOfModules.tensorUnit_eq] using
          MonoidalCategory.leftUnitor_naturality (Pproj ψ)
      rw [hunit, ← Category.assoc]
    rw [hcomm]
    simp only [Pproj, a₁, Lq, dmModuleWeightProjectorOfProjFormula_def,
      dmModuleCoactionOfProjFormula_def, dmModuleCoaction_def, Category.assoc]
    rfl
  have hfinal_rhs :
      a₁.homEquiv H (Lq.obj H)
          (Lq.map (Pproj ψ) ≫
            ((λ_ (Lq.obj H)).inv ≫ (sc ψ ▷ Lq.obj H) ≫ (λ_ (Lq.obj H)).hom)) ≫
          e₁.hom ≫ groupAlgebraCoordApply r H χ =
        if ψ = χ then Pproj χ else 0 := by
    rw [Adjunction.homEquiv_naturality_left, ← hmon ψ, Category.assoc, Category.assoc,
      Category.assoc, ← Category.assoc e₁.inv, Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc (λ_ H).inv, groupAlgebraCoordIncl_apply r H ψ χ]
    split_ifs with h
    · subst h; simp
    · simp
  exact hfinal_lhs.symm.trans (hfinal.trans hfinal_rhs)

/-- Unpacked monomial normalization of `splitTorusProjectionFormula` for an arbitrary `StackOver S`. -/
theorem splitTorus_hmon {S : Scheme.{u}} (r : ℕ)
    (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H)
    (μ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    (λ_ H).inv ≫ (groupAlgebraCoordIncl Z.X r μ ▷ H) ≫
      ((splitTorusProjectionFormula r Z hZ).moduleProjectionIso H hH).inv =
    (dmModulePullbackAdj
        (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z)
        hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).homEquiv
      H ((dmModulePullback
        (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z)
        hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)
      ((λ_ ((dmModulePullback
          (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z)
          hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).inv ≫
        (splitTorusMonomialMultiplication Z μ ▷
          (dmModulePullback
            (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z)
            hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H) ≫
        (λ_ ((dmModulePullback
          (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z)
          hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).hom) :=
  (moduleFormulaMatchesMonomials_iff (splitTorusProjectionFormula r Z hZ)).mp
    (isMonomialNormalized_moduleFormulaMatchesMonomials
      (splitTorusProjectionFormula_isMonomialNormalized r Z hZ)) H hH μ

/-- On the triple product of a trivial action, `(assoc ≫ actWhisker) ≫ actFst` equals `assoc ≫ actFst`. -/
theorem trivialAction_hfst_b_eq {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)) :
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let P_over := groupSchemeActionProduct T.X Y'
    let act := trivialDmStackGroupAction T Y
    Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp act.assoc act.actWhisker) (actFst Y'.toBase) =
      Pseudofunctor.StrongTrans.vcomp act.assoc (actFst P_over.toBase) := by
  intro YOver Y' P_over act
  apply strongTrans_eq_of_pt (P := yoneda.obj T.X.left)
  intro V x
  exact congrArg (fun k => ((k.app ⟨op V⟩).toFunctor.obj ((act.assoc.app ⟨op V⟩).toFunctor.obj x)).down.as)
    act.actWhisker_fst

end HodgeAtoms
