module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_field_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

/-- A representable open immersion of stacks is fibrewise faithful and full. -/
private theorem torsorOpenBundle_representableOpenImmersion_ff {X₀ U₀ : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom U₀ X₀)
    (openImmersion : representableOpenImmersion X₀.toSchPseudofunctor U₀.toSchPseudofunctor f)
    (b : Scheme.{u}ᵒᵖ) :
    (f.app ⟨b⟩).toFunctor.Faithful ∧ (f.app ⟨b⟩).toFunctor.Full := by
  refine ⟨⟨fun {u₁ u₂} φ₁ φ₂ h => ?_⟩, ⟨fun {u₁ u₂} α => ?_⟩⟩
  · let t₂ := pointTrans X₀.toSchPseudofunctor b.unop ((f.app ⟨b⟩).toFunctor.obj u₂)
    obtain ⟨Ω, iota, φ, hιopen, hφeqv, ⟨c1⟩, ⟨c2⟩⟩ :=
      representableOpenImmersion_pullback_representation t₂ f openImmersion
    haveI : ((φ.app ⟨b⟩).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mp hφeqv b.unop
    have hthin : ∀ {z₁ z₂ : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor}
        (g₁ g₂ : z₁ ⟶ z₂), g₁ = g₂ := by
      intro z₁ z₂ g₁ g₂
      let ω₁ := ((φ.app ⟨b⟩).toFunctor).objPreimage z₁
      let e₁ := ((φ.app ⟨b⟩).toFunctor).objObjPreimageIso z₁
      let ω₂ := ((φ.app ⟨b⟩).toFunctor).objPreimage z₂
      let e₂ := ((φ.app ⟨b⟩).toFunctor).objObjPreimageIso z₂
      obtain ⟨g₁', hg₁'⟩ := ((φ.app ⟨b⟩).toFunctor).map_surjective
        (e₁.hom ≫ g₁ ≫ e₂.symm.hom)
      obtain ⟨g₂', hg₂'⟩ := ((φ.app ⟨b⟩).toFunctor).map_surjective
        (e₁.hom ≫ g₂ ≫ e₂.symm.hom)
      have hgg : g₁' = g₂' := Discrete.hom_eq
      have heq : e₁.hom ≫ g₁ ≫ e₂.symm.hom = e₁.hom ≫ g₂ ≫ e₂.symm.hom := by
        rw [← hg₁', ← hg₂', hgg]
      have step1 : e₁.symm.hom ≫ (e₁.hom ≫ g₁ ≫ e₂.symm.hom) ≫ e₂.hom = g₁ :=
        (congrArg (e₁.symm.hom ≫ ·) (Category.assoc e₁.hom (g₁ ≫ e₂.symm.hom) e₂.hom)).trans ((congrArg (e₁.symm.hom ≫ ·) (congrArg (e₁.hom ≫ ·) (Category.assoc g₁ e₂.symm.hom e₂.hom))).trans ((congrArg (e₁.symm.hom ≫ ·) (Category.assoc e₁.hom g₁ (e₂.symm.hom ≫ e₂.hom)).symm).trans (((Category.assoc e₁.symm.hom (e₁.hom ≫ g₁) (e₂.symm.hom ≫ e₂.hom)).symm).trans ((congrArg (· ≫ (e₂.symm.hom ≫ e₂.hom)) (Category.assoc e₁.symm.hom e₁.hom g₁).symm).trans ((Category.assoc (e₁.symm.hom ≫ e₁.hom) g₁ (e₂.symm.hom ≫ e₂.hom)).trans ((congrArg (· ≫ (g₁ ≫ (e₂.symm.hom ≫ e₂.hom))) (@Iso.inv_hom_id _ _ _ _ e₁)).trans ((Category.id_comp _).trans (((congrArg (g₁ ≫ ·) (@Iso.inv_hom_id _ _ _ _ e₂)).trans (Category.comp_id _))))))))))
      have step2 : e₁.symm.hom ≫ (e₁.hom ≫ g₂ ≫ e₂.symm.hom) ≫ e₂.hom = g₂ :=
        (congrArg (e₁.symm.hom ≫ ·) (Category.assoc e₁.hom (g₂ ≫ e₂.symm.hom) e₂.hom)).trans ((congrArg (e₁.symm.hom ≫ ·) (congrArg (e₁.hom ≫ ·) (Category.assoc g₂ e₂.symm.hom e₂.hom))).trans ((congrArg (e₁.symm.hom ≫ ·) (Category.assoc e₁.hom g₂ (e₂.symm.hom ≫ e₂.hom)).symm).trans (((Category.assoc e₁.symm.hom (e₁.hom ≫ g₂) (e₂.symm.hom ≫ e₂.hom)).symm).trans ((congrArg (· ≫ (e₂.symm.hom ≫ e₂.hom)) (Category.assoc e₁.symm.hom e₁.hom g₂).symm).trans ((Category.assoc (e₁.symm.hom ≫ e₁.hom) g₂ (e₂.symm.hom ≫ e₂.hom)).trans ((congrArg (· ≫ (g₂ ≫ (e₂.symm.hom ≫ e₂.hom))) (@Iso.inv_hom_id _ _ _ _ e₁)).trans ((Category.id_comp _).trans (((congrArg (g₂ ≫ ·) (@Iso.inv_hom_id _ _ _ _ e₂)).trans (Category.comp_id _))))))))))
      rw [← step1, ← step2, heq]
    let idB : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩ :=
      ULift.up (Discrete.mk (𝟙 b.unop))
    let η₂ : (f.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
      (Cat.Hom.toNatIso (X₀.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((f.app ⟨b⟩).toFunctor.obj u₂)
    haveI : IsIso φ₁ := IsGroupoid.all_isIso φ₁
    haveI : IsIso φ₂ := IsGroupoid.all_isIso φ₂
    let g₁ : (⟨u₁, idB, asIso ((f.app ⟨b⟩).toFunctor.map φ₁) ≪≫ η₂⟩ :
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor) ⟶
        ⟨u₂, idB, η₂⟩ := ⟨φ₁, 𝟙 idB, by simp⟩
    let g₂ : (⟨u₁, idB, asIso ((f.app ⟨b⟩).toFunctor.map φ₁) ≪≫ η₂⟩ :
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor) ⟶
        ⟨u₂, idB, η₂⟩ := ⟨φ₂, 𝟙 idB, by simp [h]⟩
    exact congrArg CategoricalPullback.Hom.fst (hthin g₁ g₂)
  · have : IsGroupoid (X₀.toSchPseudofunctor.obj ⟨b⟩) := X₀.isGroupoid b.unop
    have : IsIso α := IsGroupoid.all_isIso α
    let t₂ := pointTrans X₀.toSchPseudofunctor b.unop ((f.app ⟨b⟩).toFunctor.obj u₂)
    obtain ⟨Ω, iota, φ, hιopen, hφeqv, ⟨c1⟩, ⟨c2⟩⟩ :=
      representableOpenImmersion_pullback_representation t₂ f openImmersion
    haveI : ((φ.app ⟨b⟩).toFunctor).IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mp hφeqv b.unop
    let idB : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩ :=
      ULift.up (Discrete.mk (𝟙 b.unop))
    let η₂ : (f.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
      (Cat.Hom.toNatIso (X₀.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((f.app ⟨b⟩).toFunctor.obj u₂)
    let c₁ : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
      ⟨u₁, idB, asIso α ≪≫ η₂⟩
    let c₂ : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
      ⟨u₂, idB, η₂⟩
    let ω₁ := ((φ.app ⟨b⟩).toFunctor).objPreimage c₁
    let e₁ := ((φ.app ⟨b⟩).toFunctor).objObjPreimageIso c₁
    let ω₂ := ((φ.app ⟨b⟩).toFunctor).objPreimage c₂
    let e₂ := ((φ.app ⟨b⟩).toFunctor).objObjPreimageIso c₂
    have hω : ω₁ = ω₂ := by
      have key : ∀ (ω : (schemeStack Ω).toSchPseudofunctor.obj ⟨b⟩)
          (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor)
          (e : ((φ.app ⟨b⟩).toFunctor).obj ω ≅ c), c.snd = idB →
          ω.down.as ≫ iota = 𝟙 b.unop := fun ω c e hc => by
            let e1iso : (ULift.up (Discrete.mk (ω.down.as ≫ iota)) : ULift.{u + 1} (Discrete.{u} (b.unop ⟶ b.unop))) ≅ idB :=
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c1 ⟨b⟩)).app ω).symm ≪≫
                ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t₂).app ⟨b⟩).toFunctor.mapIso e ≪≫
                eqToIso hc
            exact Discrete.eq_of_hom ((ULift.downFunctor.{u, u, u + 1} (C := Discrete (b.unop ⟶ b.unop))).map e1iso.hom)
      have h1 : ω₁.down.as ≫ iota = 𝟙 b.unop := key ω₁ c₁ e₁ rfl
      have h2 : ω₂.down.as ≫ iota = 𝟙 b.unop := key ω₂ c₂ e₂ rfl
      have hmaps : ω₁.down.as = ω₂.down.as := (cancel_mono iota).mp (h1.trans h2.symm)
      exact congrArg ULift.up (congrArg Discrete.mk hmaps)
    let isoTF : c₁ ≅ c₂ := e₁.symm ≪≫ ((φ.app ⟨b⟩).toFunctor).mapIso (eqToIso hω) ≪≫ e₂
    refine ⟨isoTF.hom.fst, ?_⟩
    have hsnd : isoTF.hom.snd = 𝟙 idB := Discrete.hom_eq
    have hw := isoTF.hom.w
    have hmap_id : (t₂.app ⟨b⟩).toFunctor.map isoTF.hom.snd =
        𝟙 ((t₂.app ⟨b⟩).toFunctor.obj idB) := by
      rw [hsnd]; exact (t₂.app ⟨b⟩).toFunctor.map_id idB
    have hc1 : c₁.iso.hom = α ≫ η₂.hom := rfl
    have hc2 : c₂.iso.hom = η₂.hom := rfl
    rw [hc1, hc2] at hw
    have hw' : (f.app ⟨b⟩).toFunctor.map isoTF.hom.fst ≫ η₂.hom = α ≫ η₂.hom := by
      rw [hw, hmap_id, Category.comp_id]
    calc (f.app ⟨b⟩).toFunctor.map isoTF.hom.fst
        = (f.app ⟨b⟩).toFunctor.map isoTF.hom.fst ≫ (η₂.hom ≫ η₂.inv) := by
          rw [η₂.hom_inv_id, Category.comp_id]
      _ = ((f.app ⟨b⟩).toFunctor.map isoTF.hom.fst ≫ η₂.hom) ≫ η₂.inv :=
          (Category.assoc _ _ _).symm
      _ = (α ≫ η₂.hom) ≫ η₂.inv := congrArg (· ≫ η₂.inv) hw'
      _ = α ≫ (η₂.hom ≫ η₂.inv) := Category.assoc _ _ _
      _ = α := by rw [η₂.hom_inv_id, Category.comp_id]

/-- The lift of a strong transformation to a full substack, followed by the inclusion,
is the original transformation. -/
private theorem torsorOpenBundle_fullSubstackLift_vcomp_ι {G Y : StackInGroupoids.{u}}
    (P : Y.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
    (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
    (φ : StackInGroupoids.Hom G Y)
    (h : ∀ (Tm : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj Tm),
      P.prop Tm ((φ.app Tm).toFunctor.obj w)) :
    Pseudofunctor.StrongTrans.vcomp (IntegralSubstack.fullSubstackLift P hStack φ h) P.ι = φ := by
  cases φ with | mk app nat nn ni nc =>
  simp only [IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
    Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax,
    Oplax.OplaxTrans.vcomp, Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
  congr 1
  funext a b f
  apply Iso.ext
  ext x
  simp
  change (nat f).hom.toNatTrans.app x ≫ 𝟙 _ = (nat f).hom.toNatTrans.app x
  exact Category.comp_id _

/-- Pasting a cell with a projection along an equality of composites, over free morphisms. -/
private def torsorOpenBundle_over_cell {Ws Xs Ys Zs : SchPseudofunctor.{u}}
    {e : Ws ⟶ Xs} {i : Xs ⟶ Ys} {jB : Ws ⟶ Ys} {π : Ys ⟶ Zs} {u : Ws ⟶ Zs}
    (hv : e ≫ i ≅ jB) (hw : jB ≫ π = u) :
    e ≫ (i ≫ π) ≅ u :=
  (α_ e i π).symm ≪≫ Bicategory.whiskerRightIso hv π ≪≫ eqToIso hw

/-- A representable open immersion `jB : UM → VB` with `VB` separated finite-type
Deligne–Mumford is, up to fibrewise equivalence over `VB`, the open complement of a
closed substack of `VB`: the closed substack cut out by the complement of the image
of `jB` on point spaces. -/
theorem torsorOpenBundle_openComplement_exists {SS : Scheme.{u}}
    {VB UM : StackOver SS} (hVB : IsSeparatedDMFiniteType VB)
    (jB : StackOver.Hom UM VB)
    (hjB : representableOpenImmersion VB.X.toSchPseudofunctor UM.X.toSchPseudofunctor
      jB.left) :
    ∃ (Z₀ : ClosedSubstack VB.X) (e : StackOver.Hom UM (Z₀.openComplement VB).1),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := UM.X.toSchPseudofunctor) (G := VB.X.toSchPseudofunctor))
        (e.left.vcomp (Z₀.openComplement VB).2.left) jB.left) ∧
      (∀ a : StackFieldPoint VB.X.toSchPseudofunctor,
        Z₀.objects.prop ⟨op a.S⟩ a.x ↔
          (show dmFiniteTypeProperStacks.points VB.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ Set.range (stackPointsMap jB.left)) := by
  classical
  have hf : ∀ (Tm : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack Tm) UM.X) (s : Tm),
      stackPointsMap jB.left (dmFiniteTypeProperStacks.pointOfScheme UM.X Tm t s) =
        dmFiniteTypeProperStacks.pointOfScheme VB.X Tm
          (Pseudofunctor.StrongTrans.vcomp t jB.left) s := by
    intro Tm t s
    rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme]
    exact stackPointsMap_ofScheme_comp t jB.left s
  have hopen := IntegralSubstack.representableOpenImmersion_points_range_isOpen jB.left hjB
    (stackPointsMap jB.left) hf
  have hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology VB.X)
      (Set.range (stackPointsMap jB.left))ᶜ :=
    @IsOpen.isClosed_compl _ (dmFiniteTypeProperStacks.pointsTopology VB.X) _ hopen
  obtain ⟨Z₀, hZ₀⟩ := exists_closedSubstack_of_isClosed VB ⟨hVB.1, hVB.2.1, hVB.2.2⟩
    (Set.range (stackPointsMap jB.left))ᶜ hTclosed
  have hP : ∀ (Tm : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : UM.X.toSchPseudofunctor.obj Tm),
      (Z₀.openComplementObjects VB.X).prop Tm ((jB.left.app Tm).toFunctor.obj x) := by
    intro Tm x K _ g hg
    have hclass : (show dmFiniteTypeProperStacks.points VB.X from
        Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
          ((VB.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((jB.left.app Tm).toFunctor.obj x))⟩) ∈
        Set.range (stackPointsMap jB.left) := by
      refine ⟨Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
        ((UM.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)⟩, ?_⟩
      have hmk := stackPointsMap_mk jB.left (Spec (.of K))
        ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩
        ((UM.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x)
      exact hmk.trans (Quot.sound ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
        𝟙 _, 𝟙 _, ⟨(Cat.Hom.toNatIso (VB.X.toSchPseudofunctor.mapId ⟨op (Spec (.of K))⟩)).app _ ≪≫
          (Cat.Hom.toNatIso (jB.left.naturality g.op.toLoc)).app x ≪≫
          (Cat.Hom.toNatIso (VB.X.toSchPseudofunctor.mapId ⟨op (Spec (.of K))⟩)).symm.app _⟩⟩)
    exact ((hZ₀ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, _⟩).mp hg) hclass
  let P := Z₀.openComplementObjects VB.X
  haveI : P.IsClosedUnderMapObj := inferInstance
  let eStrong := IntegralSubstack.fullSubstackLift P (Z₀.openComplement_isStack VB.X)
    jB.left hP
  have hvcomp : eStrong.vcomp P.ι = jB.left :=
    torsorOpenBundle_fullSubstackLift_vcomp_ι P (Z₀.openComplement_isStack VB.X) jB.left hP
  let e : StackOver.Hom UM (Z₀.openComplement VB).1 :=
    Over.homMk eStrong (hom_schemeStack_eq_of_iso
      (torsorOpenBundle_over_cell (eqToIso hvcomp) (Over.w jB)))
  have hfactor : ∀ (Tm : Scheme.{u}) (y : VB.X.toSchPseudofunctor.obj ⟨op Tm⟩),
      P.prop ⟨op Tm⟩ y → ∃ x : UM.X.toSchPseudofunctor.obj ⟨op Tm⟩,
        Nonempty ((jB.left.app ⟨op Tm⟩).toFunctor.obj x ≅ y) := by
    intro Tm y hy
    let t : StackInGroupoids.Hom (schemeStack Tm) VB.X := projectiveBundlePoint ⟨Tm, y⟩
    let i_t : (t.app ⟨op Tm⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tm))) ≅ y :=
      (Cat.Hom.toNatIso (VB.X.toSchPseudofunctor.mapId ⟨op Tm⟩)).app y
    obtain ⟨Ω, iota, φ, hιopen, hφeqv, ⟨c1⟩, ⟨c2⟩⟩ :=
      representableOpenImmersion_pullback_representation t jB.left hjB
    have hιsurj : ∀ s, ∃ y, iota.base y = s := by
      refine fun s => ?_
      by_contra hs
      push_neg at hs
      let κ := Tm.residueField s
      let g : Spec (.of κ) ⟶ Tm := Tm.fromSpecResidueField s
      have hyw : ¬ Z₀.objects.prop ⟨op (Spec (.of κ))⟩
          ((VB.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) := hy κ g
      have hclassrange : (show dmFiniteTypeProperStacks.points VB.X from
          Quot.mk _ ⟨Spec (.of κ), ⟨.of κ, Field.toIsField κ, ⟨Iso.refl _⟩⟩,
            ((VB.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)⟩) ∈
          Set.range (stackPointsMap jB.left) := by
        by_contra hnr
        exact hyw ((hZ₀ ⟨Spec (.of κ), ⟨.of κ, Field.toIsField κ, ⟨Iso.refl _⟩⟩, _⟩).mpr hnr)
      obtain ⟨x, ⟨ix⟩⟩ := IntegralSubstack.representableOpenImmersion_lift_field_point jB.left hjB _
        hf κ _ hclassrange
      have hobj : ((schemeStack Tm).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 Tm))) = ULift.up (Discrete.mk g) :=
        congrArg ULift.up (congrArg Discrete.mk (Category.comp_id g))
      have step1a : ((schemeStack Tm).toSchPseudofunctor.map g.op.toLoc ≫
            t.app ⟨op (Spec (.of κ))⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tm))) ≅
          ((VB.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((t.app ⟨op Tm⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tm))))) :=
        (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 Tm)))
      have step1 : (t.app ⟨op (Spec (.of κ))⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
          ((VB.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((t.app ⟨op Tm⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Tm))))) :=
        eqToIso (congrArg ((t.app ⟨op (Spec (.of κ))⟩).toFunctor.obj) hobj.symm) ≪≫ step1a
      let iso1 : (t.app ⟨op (Spec (.of κ))⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
          ((VB.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) :=
        step1 ≪≫ ((VB.X.toSchPseudofunctor.map g.op.toLoc).toFunctor).mapIso i_t
      let tfobj : (twoFibreProductStack jB.left t).toSchPseudofunctor.obj
          ⟨op (Spec (.of κ))⟩ :=
        ⟨x, ULift.up (Discrete.mk g), ix ≪≫ iso1.symm⟩
      haveI : ((φ.app ⟨op (Spec (.of κ))⟩).toFunctor).IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mp hφeqv _
      let ω := ((φ.app ⟨op (Spec (.of κ))⟩).toFunctor).objPreimage tfobj
      let hω := ((φ.app ⟨op (Spec (.of κ))⟩).toFunctor).objObjPreimageIso tfobj
      let ωmap : Spec (.of κ) ⟶ Ω := ω.down.as
      have hEq : ωmap ≫ iota = g := by
        let e1 : ULift.up (Discrete.mk g) ≅ ULift.up (Discrete.mk (ωmap ≫ iota)) :=
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} jB.left t).app
              ⟨op (Spec (.of κ))⟩).toFunctor.mapIso hω.symm ≪≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c1 ⟨op (Spec (.of κ))⟩)).app ω
        have hhom := hom_eq (yoneda.obj Tm) e1.hom
        exact hhom.symm
      obtain ⟨s0⟩ : Nonempty (Spec (.of κ)) := ⟨⟨⊥, inferInstance⟩⟩
      exact hs (ωmap.base s0) (by
        have h1 : (ωmap ≫ iota).base s0 = s := by
          rw [hEq]
          exact Scheme.fromSpecResidueField_apply s s0
        exact h1)
    haveI : IsIso iota := by
      have hsub : Set.range (𝟙 Tm : Tm ⟶ Tm).base ⊆ Set.range iota.base := by
        intro s _
        exact hιsurj s
      refine ⟨⟨IsOpenImmersion.lift iota (𝟙 Tm) hsub, ?_,
        IsOpenImmersion.lift_fac iota (𝟙 Tm) hsub⟩⟩
      apply (cancel_mono iota).mp
      rw [Category.assoc, IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
    let x : UM.X.toSchPseudofunctor.obj ⟨op Tm⟩ :=
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} jB.left t).app ⟨op Tm⟩).toFunctor.obj
        ((φ.app ⟨op Tm⟩).toFunctor.obj (ULift.up (Discrete.mk (inv iota))))
    refine ⟨x, ⟨?_⟩⟩
    let e2 : ((jB.left.app ⟨op Tm⟩).toFunctor.obj x) ≅
        (t.app ⟨op Tm⟩).toFunctor.obj (ULift.up (Discrete.mk (inv iota ≫ iota))) :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c2 ⟨op Tm⟩)).app
        (ULift.up (Discrete.mk (inv iota)))).symm
    exact e2 ≪≫ eqToIso (congrArg ((t.app ⟨op Tm⟩).toFunctor.obj)
      (congrArg ULift.up (congrArg Discrete.mk (CategoryTheory.IsIso.inv_hom_id iota)))) ≪≫ i_t
  have heEquiv : e.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro Tm
    have hcomp : ((P.prop ⟨op Tm⟩).lift (jB.left.app ⟨op Tm⟩).toFunctor (hP ⟨op Tm⟩)) ⋙
        (P.prop ⟨op Tm⟩).ι = (jB.left.app ⟨op Tm⟩).toFunctor := rfl
    obtain ⟨hjFat, hjFul⟩ := torsorOpenBundle_representableOpenImmersion_ff jB.left hjB (op Tm)
    haveI : ((P.prop ⟨op Tm⟩).lift (jB.left.app ⟨op Tm⟩).toFunctor (hP ⟨op Tm⟩)).Faithful :=
      ⟨fun {a b} f₁ f₂ h => hjFat.map_injective (congrArg ((P.prop ⟨op Tm⟩).ι.map) h)⟩
    haveI : ((P.prop ⟨op Tm⟩).lift (jB.left.app ⟨op Tm⟩).toFunctor (hP ⟨op Tm⟩)).Full :=
      ⟨fun {a b} α => by
        obtain ⟨k, hk⟩ := hjFul.map_surjective ((P.prop ⟨op Tm⟩).ι.map α)
        exact ⟨k, (P.prop ⟨op Tm⟩).fullyFaithfulι.map_injective hk⟩⟩
    haveI : ((P.prop ⟨op Tm⟩).lift (jB.left.app ⟨op Tm⟩).toFunctor (hP ⟨op Tm⟩)).EssSurj :=
      ⟨fun Y => by
        obtain ⟨x, ⟨ix⟩⟩ := hfactor Tm Y.1 Y.2
        exact ⟨x, ⟨Iso.mk ⟨ix.hom⟩ ⟨ix.inv⟩ (by apply InducedCategory.hom_ext; exact ix.hom_inv_id) (by apply InducedCategory.hom_ext; exact ix.inv_hom_id)⟩⟩⟩
    have hEquivT : ((P.prop ⟨op Tm⟩).lift (jB.left.app ⟨op Tm⟩).toFunctor
        (hP ⟨op Tm⟩)).IsEquivalence := {}
    exact hEquivT
  exact ⟨Z₀, e, heEquiv, ⟨eqToIso hvcomp⟩, fun a => hZ₀ a⟩

/-- A morphism of the stacks underlying two stacks over `SS` which is compatible with morphisms
over `SS` to a third stack over `SS` lies over `SS`. -/
theorem torsorOpenBundle_over_of_iso {SS : Scheme.{u}} {P P' X' : StackOver SS}
    (d : StackInGroupoids.Hom P.X P'.X) (a : StackOver.Hom P' X') (b : StackOver.Hom P X')
    (θ : @Iso (P.X.toSchPseudofunctor ⟶ X'.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (d.vcomp a.left) b.left) :
    d.vcomp P'.toBase = P.toBase := by
  let z : X'.X.toSchPseudofunctor ⟶ (schemeStack SS).toSchPseudofunctor := X'.toBase
  have h₁ : (d.vcomp a.left).vcomp X'.toBase = b.left.vcomp X'.toBase :=
    hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso θ z)
  have h₂ : d.vcomp (a.left.vcomp X'.toBase) = (d.vcomp a.left).vcomp X'.toBase :=
    (hom_schemeStack_eq_of_iso (Pseudofunctor.StrongTrans.associator d a.left X'.toBase)).symm
  have h₃ : a.left.vcomp X'.toBase = P'.toBase := Over.w a
  have h₄ : b.left.vcomp X'.toBase = P.toBase := Over.w b
  exact (congrArg (fun m : StackInGroupoids.Hom P'.X (schemeStack SS) => d.vcomp m) h₃.symm).trans
    (h₂.trans (h₁.trans h₄))


end HodgeAtoms.Stack
