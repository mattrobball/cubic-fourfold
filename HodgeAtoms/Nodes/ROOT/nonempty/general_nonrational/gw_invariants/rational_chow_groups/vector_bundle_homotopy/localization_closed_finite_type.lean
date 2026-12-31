module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_artin_property
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a stack of finite type over a scheme is itself of finite type
over that scheme. -/
@[blueprint "localization_closed_finite_type"]
theorem chowLocalizationClosedFiniteType
    {B : Scheme.{u}} (X : StackOver B)
    (Z₀ : ClosedSubstack X.X)
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.toStackOver X) := by
  let P : X.X.toSchPseudofunctor.ObjectProperty := Z₀.objects
  let _ : P.IsClosedUnderMapObj := Z₀.isClosedUnderMapObj
  let ι : Z₀.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := P.ι
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (ι.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  have subScheme : ∀ {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (p q : M ⟶ N), p = q := by
    intro V b M N p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    rfl
  have hcomp_nat_hom : ∀ {U : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ Z₀.toStack.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
      ((a ≫ ι).naturality u.toLoc).hom.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app x) := by
    intro U a b b' u x
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app a ι u.toLoc x).trans
      (Category.comp_id _)
  have hcomp_nat_inv : ∀ {U : Scheme.{u}}
      (a : (schemeStack U).toSchPseudofunctor ⟶ Z₀.toStack.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
      ((a ≫ ι).naturality u.toLoc).inv.toNatTrans.app x =
        (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro U a b b' u x
    have h2' : (a.naturality u.toLoc).hom.toNatTrans.app x ≫
        (a.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app x) (a.naturality u.toLoc).hom_inv_id
    let e := (Cat.Hom.toNatIso ((a ≫ ι).naturality u.toLoc)).app x
    have hcomp : e.hom ≫ (ι.app ⟨b'⟩).toFunctor.map ((a.naturality u.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
      change ((a ≫ ι).naturality u.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
      rw [hcomp_nat_hom]
      exact (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).symm.trans
        ((congrArg (ι.app ⟨b'⟩).toFunctor.map h2').trans
          (CategoryTheory.Functor.map_id (ι.app ⟨b'⟩).toFunctor _))
    exact (Category.comp_id e.inv).symm.trans
      ((congrArg (e.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e.inv e.hom _).symm.trans
          ((congrArg (· ≫ _) e.inv_hom_id).trans (Category.id_comp _))))
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  have hclosed : IsClosedImmersion (X := Z₀.toStack) (Y := X.X) ι :=
    Z₀.isClosedImmersion
  obtain ⟨A, hqcA, hlftA⟩ := hX.exists_atlas
  obtain ⟨R, hRclosed⟩ := hclosed.2.2 A.U A.map
  have hrep_scheme : ∃ (U_W : Scheme.{u}) (j : U_W ⟶ A.U) (e : yoneda.obj U_W ≅ R.space),
      AlgebraicGeometry.IsClosedImmersion j ∧ e.hom ≫ R.toBase = yoneda.map j := by
    obtain ⟨U_W, j, fst, hpb⟩ := hRclosed.1 (𝟙 (yoneda.obj A.U))
    have hj : AlgebraicGeometry.IsClosedImmersion j :=
      hRclosed.2 (𝟙 (yoneda.obj A.U)) fst j hpb
    have hfst : IsIso fst := hpb.isIso_fst_of_isIso
    refine ⟨U_W, j, asIso fst, hj, ?_⟩
    simpa [asIso_hom] using hpb.w
  obtain ⟨U_W, j, e, hj, he⟩ := hrep_scheme
  let jMap : (schemeStack U_W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
  let jA : StackInGroupoids.Hom (schemeStack U_W) X.X := jMap ≫ A.map
  have hpt_eq : ∀ {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩},
      pt (yoneda.obj V) x = pt (yoneda.obj V) y → x = y := by
    intro V b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V)))) h
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack U_W).toSchPseudofunctor.obj T),
      Z₀.objects.prop T ((jA.app T).toFunctor.obj w) := by
    rintro ⟨b⟩ ⟨⟨f⟩⟩
    have : (P.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
      Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨b⟩
    let c := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨e.hom.app b f⟩⟩)
    have hcsnd : c.snd = (jMap.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ U_W)) from ⟨⟨f⟩⟩) := by
      apply hpt_eq
      change R.toBase.app b (e.hom.app b f) = f ≫ j
      have hhe := congrArg (fun η => η.app b f) he
      simpa using hhe
    have hiso : (ι.app ⟨b⟩).toFunctor.obj c.fst ≅
        (jA.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ U_W)) from ⟨⟨f⟩⟩) :=
      c.iso ≪≫ (A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso hcsnd)
    exact (P.prop ⟨b⟩).prop_of_iso hiso c.fst.property
  let pW : (schemeStack U_W).toSchPseudofunctor ⟶ Z₀.toStack.toSchPseudofunctor :=
    Z₀.lift jA hmem
  have hrep_transport : ∀ {Q : BaseHomProperty.{u}},
      IsRepresentableWith Q A.map → IsRepresentableWith Q pW := by
    intro Q hQ
    refine ⟨(schemeStack U_W).isGroupoid, hclosed.1, fun T t => ?_⟩
    obtain ⟨RA, hRA⟩ := hQ.2.2 T (t ≫ ι)
    let forward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (pW.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (A.map.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
      { obj := fun c =>
          ⟨(jMap.app ⟨b⟩).toFunctor.obj c.fst, c.snd, (ι.app ⟨b⟩).toFunctor.mapIso c.iso⟩
        map := fun k =>
          ⟨(jMap.app ⟨b⟩).toFunctor.map k.fst, k.snd,
            (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _).symm.trans
              ((congrArg (ι.app ⟨b⟩).toFunctor.map k.w).trans
                (CategoryTheory.Functor.map_comp (ι.app ⟨b⟩).toFunctor _ _))⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _ }
    have hReq : ∀ b, (R.equiv b).IsEquivalence := R.isEquivalence
    let E (b : Scheme.{u}ᵒᵖ) := (R.equiv b).asEquivalence
    let qObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        CategoricalPullback (ι.app ⟨b⟩).toFunctor (A.map.app ⟨b⟩).toFunctor :=
      ⟨(t.app ⟨b⟩).toFunctor.obj d.snd, d.fst, d.iso.symm⟩
    let rObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
      (E b).inverse.obj (qObj b d)
    let uW (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor) :
        (schemeStack U_W).toSchPseudofunctor.obj ⟨b⟩ :=
      ⟨⟨e.inv.app b (pt R.space (rObj b d))⟩⟩
    have hj_eq : ∀ (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (A.map.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor),
        (jMap.app ⟨b⟩).toFunctor.obj (uW b d) = d.fst := by
      intro b d
      apply hpt_eq
      change (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d))) = pt (yoneda.obj A.U) d.fst
      have hhe := congrArg (fun η => η.app b (e.inv.app b (pt R.space (rObj b d)))) he.symm
      have hinv : e.hom.app b (e.inv.app b (pt R.space (rObj b d))) = pt R.space (rObj b d) :=
        congrArg (fun η => η.app b (pt R.space (rObj b d))) e.inv_hom_id
      have hcounit : pt (yoneda.obj A.U) ((R.equiv b).obj (rObj b d)).snd = pt (yoneda.obj A.U) d.fst :=
        hom_eq (yoneda.obj A.U) ((E b).counitIso.app (qObj b d)).hom.snd
      have hmk : (⟨⟨pt R.space (rObj b d)⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = rObj b d := by
        rcases rObj b d with ⟨⟨x⟩⟩
        rfl
      calc (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d)))
          = R.toBase.app b (e.hom.app b (e.inv.app b (pt R.space (rObj b d)))) := hhe
        _ = R.toBase.app b (pt R.space (rObj b d)) := congrArg (R.toBase.app b) hinv
        _ = pt (yoneda.obj A.U) ((R.equiv b).obj (rObj b d)).snd :=
            congrArg (fun z => pt (yoneda.obj A.U) ((R.equiv b).obj z).snd) hmk
        _ = pt (yoneda.obj A.U) d.fst := hcounit
    let backward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (A.map.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (pW.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun d =>
          ⟨uW b d, d.snd, (hff b).preimageIso
            ((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso)⟩
        map := fun {d₁ d₂} k =>
          have hkw : (A.map.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom =
              d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
          have hq : qObj b d₁ ⟶ qObj b d₂ :=
            { fst := (t.app ⟨b⟩).toFunctor.map k.snd
              snd := k.fst
              w := by
                show (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv =
                  d₁.iso.inv ≫ (A.map.app ⟨b⟩).toFunctor.map k.fst
                have h1 : d₁.iso.inv ≫ (d₁.iso.hom ≫ (ι.app ⟨b⟩).toFunctor.map
                    ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ d₂.iso.inv =
                    (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv :=
                  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d₂.iso.inv)
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ _) d₁.iso.inv_hom_id).trans (Category.id_comp _))))
                have h2 : d₁.iso.inv ≫ ((A.map.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom) ≫ d₂.iso.inv =
                    d₁.iso.inv ≫ (A.map.app ⟨b⟩).toFunctor.map k.fst :=
                  congrArg (d₁.iso.inv ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg (_ ≫ ·) d₂.iso.hom_inv_id).trans (Category.comp_id _)))
                exact h1.symm.trans
                  ((congrArg (fun x => d₁.iso.inv ≫ x ≫ d₂.iso.inv) hkw.symm).trans h2) }
          have hr : pt R.space (rObj b d₁) = pt R.space (rObj b d₂) :=
            hom_eq R.space ((E b).inverse.map hq)
          have hu : uW b d₁ = uW b d₂ := by
            change (⟨⟨e.inv.app b (pt R.space (rObj b d₁))⟩⟩ :
              ULift.{u + 1} (Discrete (b.unop ⟶ U_W))) = ⟨⟨e.inv.app b (pt R.space (rObj b d₂))⟩⟩
            rw [hr]
          { fst := eqToHom hu
            snd := k.snd
            w := (hff b).map_injective (by
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              dsimp only [CategoryTheory.Functor.FullyFaithful.preimageIso]
              rw [(hff b).map_preimage, (hff b).map_preimage]
              change (A.map.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hu)) ≫
                  ((A.map.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₂)) ≫ d₂.iso.hom) =
                ((A.map.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₁)) ≫ d₁.iso.hom) ≫
                  (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ d₂.iso.hom)
                  ((CategoryTheory.Functor.map_comp (A.map.app ⟨b⟩).toFunctor _ _).symm.trans
                    ((congrArg (A.map.app ⟨b⟩).toFunctor.map (subScheme _ _)).trans
                      (CategoryTheory.Functor.map_comp (A.map.app ⟨b⟩).toFunctor _ _)))).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) hkw).trans (Category.assoc _ _ _).symm)))) }
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact subScheme _ _ }
    let pbEquivW (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (pW.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
          CategoricalPullback (A.map.app ⟨b⟩).toFunctor ((t ≫ ι).app ⟨b⟩).toFunctor :=
      { functor := forward b
        inverse := backward b
        unitIso := NatIso.ofComponents (fun c => by
          have hcfst : c.fst = uW b ((forward b).obj c) := by
            rcases c with ⟨⟨⟨f⟩⟩, s, iso⟩
            let d := (forward b).obj ⟨⟨⟨f⟩⟩, s, iso⟩
            let z := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
              ⟨⟨e.hom.app b f⟩⟩)
            have hzsnd : z.snd = d.fst := by
              apply hpt_eq
              change R.toBase.app b (e.hom.app b f) = f ≫ j
              have hhe := congrArg (fun η => η.app b f) he
              simpa using hhe
            let m : z ⟶ qObj b d :=
              { fst := (hff b).preimage
                  (z.iso.hom ≫ (A.map.app ⟨b⟩).toFunctor.map (eqToHom hzsnd) ≫
                    (ι.app ⟨b⟩).toFunctor.map iso.hom)
                snd := eqToHom hzsnd
                w := by
                  show (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage _) ≫
                      ((ι.app ⟨b⟩).toFunctor.mapIso iso).inv =
                    z.iso.hom ≫ (A.map.app ⟨b⟩).toFunctor.map (eqToHom hzsnd)
                  exact (congrArg (· ≫ _) ((hff b).map_preimage _)).trans
                    ((Category.assoc _ _ _).trans
                      (congrArg (z.iso.hom ≫ ·)
                        ((Category.assoc _ _ _).trans
                          ((congrArg (_ ≫ ·) ((ι.app ⟨b⟩).toFunctor.mapIso iso).hom_inv_id).trans
                            (Category.comp_id _))))) }
            let m' : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
                ⟨⟨e.hom.app b f⟩⟩) ⟶ (R.equiv b).obj (rObj b d) :=
              m ≫ ((E b).counitIso.app (qObj b d)).inv
            have hreq : e.hom.app b f = pt R.space (rObj b d) :=
              hom_eq R.space ((R.equiv b).preimage m')
            have hfeq : f = e.inv.app b (pt R.space (rObj b d)) := by
              rw [← hreq]
              exact (congrArg (fun η => η.app b f) e.hom_inv_id).symm
            exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ U_W)))) hfeq
          refine CategoricalPullback.mkIso (eqToIso hcfst) (Iso.refl _) ?_
          apply (hff b).map_injective
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          change (A.map.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (pW.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
                (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
                (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
                  ((forward b).obj c).iso).hom)) =
            (ι.app ⟨b⟩).toFunctor.map c.iso.hom ≫
              (ι.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 c.snd))
          have hmp := (hff b).map_preimage
            (X := (pW.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
            (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
            (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
              ((forward b).obj c).iso).hom)
          rw [hmp, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
          change (A.map.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              ((A.map.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b ((forward b).obj c))) ≫
                (ι.app ⟨b⟩).toFunctor.map c.iso.hom) =
            (ι.app ⟨b⟩).toFunctor.map c.iso.hom
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _)
              ((CategoryTheory.Functor.map_comp (A.map.app ⟨b⟩).toFunctor _ _).symm.trans
                ((congrArg (A.map.app ⟨b⟩).toFunctor.map (subScheme _ _)).trans
                  (CategoryTheory.Functor.map_id (A.map.app ⟨b⟩).toFunctor _)))).trans
              (Category.id_comp _))) (by
          intro c₁ c₂ k
          apply CategoricalPullback.hom_ext <;> exact subScheme _ _)
        counitIso := NatIso.ofComponents (fun d =>
          CategoricalPullback.mkIso (eqToIso (hj_eq b d)) (Iso.refl _) (by
            change (A.map.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d)) ≫ d.iso.hom =
              (ι.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (pW.app ⟨b⟩).toFunctor.obj (uW b d))
                (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
                (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)) ≫
                ((t ≫ ι).app ⟨b⟩).toFunctor.map (𝟙 d.snd)
            have hmp := (hff b).map_preimage
              (X := (pW.app ⟨b⟩).toFunctor.obj (uW b d))
              (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
              (((A.map.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)
            rw [hmp, CategoryTheory.Functor.map_id]
            exact (Category.comp_id _).symm)) (by
          intro d₁ d₂ k
          apply CategoricalPullback.hom_ext <;> exact subScheme _ _) }
    have hForwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pW t u ⋙ forward b' ≅
          forward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (t ≫ ι) u := by
      intro b b' u
      refine NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso ((Cat.Hom.toNatIso (jMap.naturality u.toLoc)).app c.fst)
          (Iso.refl _) ?_) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact subScheme _ _)
      change (A.map.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (t ≫ ι) u).obj ((forward b).obj c)).iso.hom =
        (ι.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pW t u).obj c).iso.hom) ≫
          ((t ≫ ι).app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (Category.comp_id _).symm
      have hlift : (ι.app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (jA.naturality u.toLoc).hom.toNatTrans.app c.fst :=
        (P.prop ⟨b'⟩).fullyFaithfulι.map_preimage
          (X := (((schemeStack U_W).toSchPseudofunctor.map u.toLoc ≫ pW.app ⟨b'⟩).toFunctor.obj c.fst))
          (Y := ((pW.app ⟨b⟩ ≫ Z₀.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst))
          ((jA.naturality u.toLoc).hom.toNatTrans.app c.fst)
      have h2 : (ι.app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (A.map.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (A.map.naturality u.toLoc).hom.toNatTrans.app ((jMap.app ⟨b⟩).toFunctor.obj c.fst) :=
        hlift.trans (Pseudofunctor.StrongTrans.comp_naturality_hom_app jMap A.map u.toLoc c.fst)
      have h3 : (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          ((t ≫ ι).naturality u.toLoc).inv.toNatTrans.app c.snd :=
        (hcomp_nat_inv t u c.snd).symm
      rw [h2fp A.map (t ≫ ι) u ((forward b).obj c), h2fp pW t u c]
      have hrhs : (ι.app ⟨b'⟩).toFunctor.map
          ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (Z₀.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          (ι.app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (ι.app ⟨b'⟩).toFunctor.map
              ((Z₀.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
            (ι.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) :=
        (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _).trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (ι.app ⟨b'⟩).toFunctor _ _))
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h2.symm).trans
          (congrArg (fun x =>
            (ι.app ⟨b'⟩).toFunctor.map ((pW.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (ι.app ⟨b'⟩).toFunctor.map
                ((Z₀.toStack.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫ x)
            h3.symm))).trans hrhs.symm
    have hBackwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (t ≫ ι) u ⋙ backward b' ≅
          backward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pW t u := fun u =>
      (CategoryTheory.Functor.leftUnitor _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (pbEquivW _).counitIso.symm _ ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (backward _)
          ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (hForwardNat u).symm (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pW t u)
              (pbEquivW _).unitIso.symm ≪≫
            CategoryTheory.Functor.rightUnitor _)
    let SW : SpaceRep pW t :=
      { space := RA.space
        isAlgebraicSpace := RA.isAlgebraicSpace
        equiv := fun b => RA.equiv b ⋙ backward b
        isEquivalence := fun b =>
          have := RA.isEquivalence b
          ((RA.equiv b).asEquivalence.trans (pbEquivW b).symm).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (RA.naturality u) (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (RA.equiv _) (hBackwardNat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have hbase : SW.toBase = RA.toBase := by
      ext b x
      rfl
    exact ⟨SW, hbase.symm ▸ hRA⟩
  have hstrW : (Z₀.toStackOver X).str ((pW.app (.mk (op U_W))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U_W ⟶ U_W)) from ⟨⟨𝟙 U_W⟩⟩)) =
      j ≫ X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) := by
    let idUW : (schemeStack U_W).toSchPseudofunctor.obj ⟨op U_W⟩ := ⟨⟨𝟙 U_W⟩⟩
    let idAU : (schemeStack A.U).toSchPseudofunctor.obj ⟨op A.U⟩ := ⟨⟨𝟙 A.U⟩⟩
    have hLHS : (Z₀.toStackOver X).str ((pW.app ⟨op U_W⟩).toFunctor.obj idUW) =
        X.str ((A.map.app ⟨op U_W⟩).toFunctor.obj
          (((schemeStack A.U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj idAU)) := by
      have heq_obj : (jMap.app ⟨op U_W⟩).toFunctor.obj idUW =
          ((schemeStack A.U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj idAU := by
        apply hpt_eq
        change 𝟙 U_W ≫ j = j ≫ 𝟙 A.U
        rw [Category.id_comp, Category.comp_id]
      change X.str ((A.map.app ⟨op U_W⟩).toFunctor.obj ((jMap.app ⟨op U_W⟩).toFunctor.obj idUW)) = _
      rw [heq_obj]
    rw [hLHS]
    let m₁ := (X.toBase.app ⟨op U_W⟩).toFunctor.map
      ((A.map.naturality j.op.toLoc).hom.toNatTrans.app idAU)
    let m₂ := (X.toBase.naturality j.op.toLoc).hom.toNatTrans.app
      ((A.map.app ⟨op A.U⟩).toFunctor.obj idAU)
    exact (hom_eq (yoneda.obj B) (m₁ ≫ m₂)).trans (pt_map (yoneda.obj B) j _)
  let AW : SmoothAtlas Z₀.toStack.toSchPseudofunctor :=
    { U := U_W
      map := pW
      isSmooth := hrep_transport A.isSmooth
      isSurjective := hrep_transport A.isSurjective }
  have hAlgW : IsAlgebraicStack Z₀.toStack := ((HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_artin_property hX.isAlgebraicStack) Z₀).1
  refine ⟨hAlgW, AW, ?_, ?_⟩
  · change QuasiCompact ((Z₀.toStackOver X).str ((pW.app (.mk (op U_W))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U_W ⟶ U_W)) from ⟨⟨𝟙 U_W⟩⟩)))
    rw [hstrW]
    have : AlgebraicGeometry.IsClosedImmersion j := hj
    have : QuasiCompact (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hqcA
    infer_instance
  · change LocallyOfFiniteType ((Z₀.toStackOver X).str ((pW.app (.mk (op U_W))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U_W ⟶ U_W)) from ⟨⟨𝟙 U_W⟩⟩)))
    rw [hstrW]
    have : AlgebraicGeometry.IsClosedImmersion j := hj
    have : LocallyOfFiniteType (X.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hlftA
    infer_instance


end HodgeAtoms.Stack
