module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The inverse image along a morphism of stacks in groupoids is a closed substack.
Its test objects are exactly those whose images belong to the given closed substack. -/
@[blueprint "closed_substack_scheme_theoretic_inverse_image"]
theorem ClosedSubstack.existsUnique_inverseImage {X Y : StackInGroupoids.{u}}
    (W : ClosedSubstack Y) (f : StackInGroupoids.Hom X Y) :
    ∃! Z : ClosedSubstack X, ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : X.toSchPseudofunctor.obj T),
      Z.objects.prop T x ↔ W.objects.prop T ((f.app T).toFunctor.obj x) := by
  let P : Y.toSchPseudofunctor.ObjectProperty := W.objects
  let hIso : P.IsClosedUnderIsomorphisms := W.isClosedUnderIsomorphisms
  let _ : P.IsClosedUnderMapObj := W.isClosedUnderMapObj
  let R := inverseImage f P
  let _ : R.IsClosedUnderIsomorphisms := ⟨fun T => ⟨by
    intro x y e hx
    let _ := hIso.isClosedUnderIsomorphisms T
    exact (P.prop T).prop_of_iso ((f.app T).toFunctor.mapIso e) hx⟩⟩
  let _ : R.IsClosedUnderMapObj := ⟨by
    intro T T' x hx g
    let _ := hIso.isClosedUnderIsomorphisms T'
    exact (P.prop T').prop_of_iso ((Cat.Hom.toNatIso (f.naturality g)).symm.app x)
      (P.map_obj hx g)⟩
  have hP : P.fullsubcategory.IsStack Scheme.fppfTopology :=
    W.isStack
  let _ := X.isStack
  let _ := Y.isStack
  have localP := (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
    (fun T => Y.isGroupoid T.unop) P).mp hP
  have hR : R.fullsubcategory.IsStack Scheme.fppfTopology := by
    apply (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun T => X.isGroupoid T.unop) R).mpr
    intro T x S hS hx
    apply localP ((f.app ⟨op T⟩).toFunctor.obj x) S hS
    intro T' g hg
    let _ := hIso.isClosedUnderIsomorphisms ⟨op T'⟩
    exact (P.prop ⟨op T'⟩).prop_of_iso
      ((Cat.Hom.toNatIso (f.naturality g.op.toLoc)).app x) (hx g hg)
  have hclosed : IsClosedImmersion (X := ⟨R.fullsubcategory,
      objectProperty_fullsubcategory_isGroupoid X R, hR⟩) (Y := X) R.ι := by
    refine ⟨objectProperty_fullsubcategory_isGroupoid X R, X.isGroupoid, ?_⟩
    intro T t
    have hW : IsClosedImmersion (X := ⟨P.fullsubcategory,
        objectProperty_fullsubcategory_isGroupoid Y P, hP⟩) (Y := Y) P.ι :=
      W.isClosedImmersion
    let composed := Pseudofunctor.StrongTrans.vcomp t f
    obtain ⟨rep, hrep⟩ := hW.2.2 T composed
    let compare (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (P.ι.app ⟨b⟩).toFunctor (composed.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (R.ι.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := {
      obj z :=
        let _ := hIso.isClosedUnderIsomorphisms ⟨b⟩
        ⟨⟨(t.app ⟨b⟩).toFunctor.obj z.snd, (P.prop ⟨b⟩).prop_of_iso z.iso z.fst.2⟩,
          z.snd, Iso.refl _⟩
      map m := ⟨ObjectProperty.homMk ((t.app ⟨b⟩).toFunctor.map m.snd), m.snd, by
        change (t.app ⟨b⟩).toFunctor.map m.snd ≫ 𝟙 _ =
          𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map m.snd
        simp⟩
      map_id x := by
        apply CategoricalPullback.hom_ext
        · apply ObjectProperty.hom_ext
          exact (t.app ⟨b⟩).toFunctor.map_id x.snd
        · rfl
      map_comp m n := by
        apply CategoricalPullback.hom_ext
        · apply ObjectProperty.hom_ext
          exact (t.app ⟨b⟩).toFunctor.map_comp m.snd n.snd
        · rfl }
    have compareEquiv (b : Scheme.{u}ᵒᵖ) : (compare b).IsEquivalence := by
      let tb := (t.app ⟨b⟩).toFunctor
      let tf := (composed.app ⟨b⟩).toFunctor
      let _ : (compare b).Full := ⟨by
        intro x y m
        let pre : x ⟶ y := ⟨ObjectProperty.homMk (x.iso.hom ≫ tf.map m.snd ≫ y.iso.inv),
          m.snd, by
            change (x.iso.hom ≫ tf.map m.snd ≫ y.iso.inv) ≫ y.iso.hom =
              x.iso.hom ≫ tf.map m.snd
            simp⟩
        refine ⟨pre, CategoricalPullback.hom_ext ?_ rfl⟩
        apply ObjectProperty.hom_ext
        have hm := m.w
        change m.fst.hom ≫ 𝟙 _ = 𝟙 _ ≫ tb.map m.snd at hm
        change tb.map m.snd = m.fst.hom
        simpa using hm.symm⟩
      let _ : (compare b).Faithful := ⟨by
        intro x y φ ψ h
        have right : φ.snd = ψ.snd := congrArg (fun m => m.snd) h
        refine CategoricalPullback.hom_ext ?_ right
        apply ObjectProperty.hom_ext
        apply (cancel_mono y.iso.hom).1
        exact φ.w.trans ((congrArg (fun s => x.iso.hom ≫ tf.map s) right).trans ψ.w.symm)⟩
      let _ : (compare b).EssSurj := ⟨by
        intro z
        let _ := hIso.isClosedUnderIsomorphisms ⟨b⟩
        let x : CategoricalPullback (P.ι.app ⟨b⟩).toFunctor tf :=
          ⟨⟨tf.obj z.snd, (P.prop ⟨b⟩).prop_of_iso
              ((f.app ⟨b⟩).toFunctor.mapIso z.iso) z.fst.2⟩, z.snd, Iso.refl _⟩
        refine ⟨x, ⟨CategoricalPullback.mkIso (ObjectProperty.isoMk (R.prop ⟨b⟩) z.iso.symm)
          (Iso.refl _) ?_⟩⟩
        change z.iso.inv ≫ z.iso.hom = 𝟙 _ ≫ tb.map (𝟙 _)
        simp [tb]⟩
      exact { }
    have compareNaturality {b b' : Scheme.{u}ᵒᵖ} (a : b ⟶ b') :
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} P.ι composed a ⋙ compare b' ≅
          compare b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} R.ι t a := by
      refine NatIso.ofComponents (fun z => CategoricalPullback.mkIso
        (ObjectProperty.isoMk (R.prop ⟨b'⟩) ((Cat.Hom.toNatIso (t.naturality a.toLoc)).app z.snd))
        (Iso.refl _) ?_) ?_
      · let n := (Cat.Hom.toNatIso (t.naturality a.toLoc)).app z.snd
        change n.hom ≫ (((TauCeti.Stack.twoFiberProduct.{u + 1, u} R.ι t).map a.toLoc).toFunctor.obj
          ((compare b).obj z)).iso.hom = 𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
        rw [twoFibreProduct_map_obj_iso_hom.{u, u + 1} R.ι t a ((compare b).obj z)]
        change n.hom ≫ 𝟙 _ ≫ (X.toSchPseudofunctor.map a.toLoc).toFunctor.map (𝟙 _) ≫ n.inv =
          𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
        simp
      · intro x y m
        apply CategoricalPullback.hom_ext
        · apply ObjectProperty.hom_ext
          exact (Cat.Hom.toNatIso (t.naturality a.toLoc)).hom.naturality m.snd
        · let map := ((schemeStack T).toSchPseudofunctor.map a.toLoc).toFunctor.map m.snd
          change map ≫ 𝟙 _ = 𝟙 _ ≫ map
          simp
    let pulledBackRep : SpaceRep R.ι t := {
      space := rep.space
      isAlgebraicSpace := rep.isAlgebraicSpace
      equiv b := rep.equiv b ⋙ compare b
      isEquivalence b := by
        let _ := rep.isEquivalence b
        let _ := compareEquiv b
        infer_instance
      naturality {b b'} a := (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (rep.naturality a) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (rep.equiv b) (compareNaturality a) ≪≫
        (Functor.associator _ _ _).symm }
    exact ⟨pulledBackRep, hrep⟩
  let Z : ClosedSubstack X := ClosedSubstack.mk R inferInstance inferInstance hR hclosed
  refine ⟨Z, fun T x => Iff.rfl, ?_⟩
  intro V hV
  exact le_antisymm (ClosedSubstack.le_iff.mpr fun T x => (hV T x).mp)
    (ClosedSubstack.le_iff.mpr fun T x => (hV T x).mpr)

end HodgeAtoms.Stack
