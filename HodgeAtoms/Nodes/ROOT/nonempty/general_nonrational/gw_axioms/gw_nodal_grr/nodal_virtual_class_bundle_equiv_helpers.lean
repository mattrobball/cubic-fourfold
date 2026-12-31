module

public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.base_change_section.api
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.normal_cone_clopen
import HodgeAtoms.Nodes.«def».chow.section_stack_equivalences
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.dm_automorphism_trivial_locus
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- If the bottom arrow of a 2-Cartesian square of stacks in groupoids is a fibrewise equivalence,
then the top arrow is also a fibrewise equivalence. -/
theorem isFiberwiseEquiv_of_isTwoCartesian_bottom
    {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom)
    (hb : bottom.IsFiberwiseEquiv) :
    top.IsFiberwiseEquiv := by
  obtain ⟨cell, hEq⟩ := h.exists_lift_isEquivalence
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff top).2 fun T => ?_
  have : (bottom.app ⟨op T⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff bottom).1 hb T
  have : IsGroupoid (C.toSchPseudofunctor.obj ⟨op T⟩) := C.isGroupoid T
  have : IsGroupoid (D.toSchPseudofunctor.obj ⟨op T⟩) := D.isGroupoid T
  have : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      right bottom top left cell).app ⟨op T⟩).toFunctor.IsEquivalence := hEq (op T)
  let F := (right.app ⟨op T⟩).toFunctor
  let G := (bottom.app ⟨op T⟩).toFunctor
  have hπ₁ : (CategoricalPullback.π₁ F G).IsEquivalence := by
    have : (CategoricalPullback.π₁ F G).Full :=
      { map_surjective := fun {p₁ p₂} f => by
          let mD : G.obj p₁.snd ⟶ G.obj p₂.snd :=
            p₁.iso.inv ≫ F.map f ≫ p₂.iso.hom
          obtain ⟨g, hg⟩ := G.map_surjective mD
          refine ⟨{ fst := f, snd := g, w := ?_ }, rfl⟩
          rw [hg]
          simp [mD] }
    have : (CategoricalPullback.π₁ F G).Faithful :=
      { map_injective := fun {p₁ p₂} {u₁ u₂} hf => by
          have hf' : u₁.fst = u₂.fst := hf
          have hG : G.map u₁.snd = G.map u₂.snd := by
            have h1 := u₁.w
            have h2 := u₂.w
            rw [hf'] at h1
            exact (cancel_epi p₁.iso.hom).1 (h1.symm.trans h2)
          exact CategoricalPullback.Hom.ext hf' (G.map_injective hG) }
    have : (CategoricalPullback.π₁ F G).EssSurj :=
      { mem_essImage := fun b => by
          let c := G.objPreimage (F.obj b)
          let e : F.obj b ≅ G.obj c := (G.objObjPreimageIso (F.obj b)).symm
          exact ⟨⟨b, c, e⟩, ⟨Iso.refl b⟩⟩ }
    exact { }
  have hcomp :
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
          right bottom top left cell).app ⟨op T⟩).toFunctor ⋙
        CategoricalPullback.π₁ F G =
      (top.app ⟨op T⟩).toFunctor := rfl
  rw [← hcomp]
  infer_instance

/-- Helper for `exists_bundleTotal_equiv_of_sectionIso`: lifts `univ` on a section stack `V` of
a sheaf `M` to a self-equivalence `Φ` carrying `univ` to `cartesianBundleSectionStack_sec`. -/
private theorem exists_stdLift_of_sheaf
    {X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (Q : X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{u})
    (hQ : M.obj = Q)
    (univ : ((map (cartesianBundleSectionStack X M).2.1).op ⋙
      (Q ⋙ CategoryTheory.forget AddCommGrpCat)).sections)
    (hrep : (sectionElementsPrecomp (map (cartesianBundleSectionStack X M).2.1).op
      (Q ⋙ CategoryTheory.forget AddCommGrpCat) univ).IsEquivalence) :
    ∃ Φ : StackInGroupoids.Hom (cartesianBundleSectionStack X M).1
        (cartesianBundleSectionStack X M).1,
      Φ.vcomp (cartesianBundleSectionStack X M).2.1 = (cartesianBundleSectionStack X M).2.1 ∧
      Φ.IsFiberwiseEquiv ∧
      ∀ y : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieck,
        ∃ hy : cartesianBundleSectionStack_base M Φ y =
            (map (cartesianBundleSectionStack X M).2.1).obj y,
          cartesianBundleSectionStack_sec M Φ y =
            (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hy).op
              (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
                (op ((map (cartesianBundleSectionStack X M).2.1).obj y))) hQ.symm)
                (univ.1 (op y))) := by
  subst hQ
  let proj := (cartesianBundleSectionStack X M).2.1
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let s : ∀ y : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieck,
      F.obj (op ((map proj).obj y)) := fun y => univ.1 (op y)
  have hs : ∀ {y' y : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieck}
      (f : y' ⟶ y), s y' = F.map ((map proj).map f).op (s y) :=
    fun f => (univ.2 f.op).symm
  let Φ : StackInGroupoids.Hom (cartesianBundleSectionStack X M).1
      (cartesianBundleSectionStack X M).1 :=
    cartesianBundleSectionStack_lift M proj s hs
  have hΦproj : Φ.vcomp proj = proj :=
    cartesianBundleSectionStack_lift_proj M proj s hs
  let eRep := sectionElementsPrecomp (map proj).op F univ
  have : eRep.IsEquivalence := hrep
  have hΦeq : Φ.IsFiberwiseEquiv :=
    cartesianBundleSectionStack_lift_isFiberwiseEquiv M proj s hs eRep
      (fun y => sectionElementsPrecomp_obj (map proj).op F univ y)
      (by
        dsimp only [eRep]
        rw [sectionElementsPrecomp_def]
        rfl)
  refine ⟨Φ, hΦproj, hΦeq, fun y => ?_⟩
  have hy : cartesianBundleSectionStack_base M Φ y = (map proj).obj y :=
    (cartesianBundleSectionStack_base_eq M Φ y).trans (congrArg (fun q => (map q).obj y) hΦproj)
  exact ⟨hy, cartesianBundleSectionStack_lift_sec M proj s hs y⟩

/-- Helper for `exists_bundleTotal_equiv_of_sectionIso` working directly on sheaves `N` and `M`
with `N.obj = QN` and `M.obj = QM` substituted. -/
private theorem exists_sectionStack_equiv_of_presheafIso
    {Z Z' : StackInGroupoids.{u}}
    (N : Sheaf ((Pseudofunctor.CoGrothendieck.forget Z.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget Z'.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (QN : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{u})
    (QM : Z'.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{u})
    (hQN : N.obj = QN) (hQM : M.obj = QM)
    (univ : ((map (cartesianBundleSectionStack Z N).2.1).op ⋙
      (QN ⋙ CategoryTheory.forget AddCommGrpCat)).sections)
    (hrep : (sectionElementsPrecomp (map (cartesianBundleSectionStack Z N).2.1).op
      (QN ⋙ CategoryTheory.forget AddCommGrpCat) univ).IsEquivalence)
    (univ' : ((map (cartesianBundleSectionStack Z' M).2.1).op ⋙
      (QM ⋙ CategoryTheory.forget AddCommGrpCat)).sections)
    (hrep' : (sectionElementsPrecomp (map (cartesianBundleSectionStack Z' M).2.1).op
      (QM ⋙ CategoryTheory.forget AddCommGrpCat) univ').IsEquivalence)
    (e : StackInGroupoids.Hom Z Z') (he : e.IsFiberwiseEquiv)
    (α : (QN ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (map e).op ⋙ (QM ⋙ CategoryTheory.forget AddCommGrpCat)) :
    ∃ (u : StackInGroupoids.Hom (cartesianBundleSectionStack Z N).1
        (cartesianBundleSectionStack Z' M).1),
      u.IsFiberwiseEquiv ∧
      IsTwoCartesian u (cartesianBundleSectionStack Z N).2.1
        (cartesianBundleSectionStack Z' M).2.1 e ∧
      ∃ θ : map u ⋙ map (cartesianBundleSectionStack Z' M).2.1 ≅
          map (cartesianBundleSectionStack Z N).2.1 ⋙ map e,
        (∀ y, (θ.hom.app y).base = 𝟙 _) ∧
        ∀ y : (cartesianBundleSectionStack Z N).1.toSchPseudofunctor.CoGrothendieck,
          univ'.1 (op ((map u).obj y)) =
            (QM ⋙ CategoryTheory.forget AddCommGrpCat).map (θ.hom.app y).op
              (α.hom.app (op ((map (cartesianBundleSectionStack Z N).2.1).obj y))
                (univ.1 (op y))) := by
  subst hQN hQM
  let VT := (cartesianBundleSectionStack Z N).1
  let VT' := (cartesianBundleSectionStack Z' M).1
  let pV : VT.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    (cartesianBundleSectionStack Z N).2.1
  let pV' : VT'.toSchPseudofunctor ⟶ Z'.toSchPseudofunctor :=
    (cartesianBundleSectionStack Z' M).2.1
  let FN := N.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let FM := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  obtain ⟨Φ, hΦproj, hΦeq, hΦsec⟩ := exists_stdLift_of_sheaf N N.obj rfl univ hrep
  obtain ⟨Φ', hΦ'proj, hΦ'eq, hΦ'sec⟩ := exists_stdLift_of_sheaf M M.obj rfl univ' hrep'
  obtain ⟨L, hLproj, sqL, -, hLsec⟩ :=
    cartesianBundleSectionStack_baseChangeSquareAt_sec e N M α
  have hLcart : IsTwoCartesian (A := VT) (B := VT') (C := Z) (D := Z') L pV pV' e :=
    ⟨sqL.square, sqL.apex_eq, sqL.fst_heq, sqL.snd_heq⟩
  have hLeq : StackInGroupoids.Hom.IsFiberwiseEquiv (X := VT) (Y := VT') L :=
    isFiberwiseEquiv_of_isTwoCartesian_bottom hLcart he
  have hΦ'app : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (Φ'.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ').1 hΦ'eq a.as.unop
  let Φ''' : VT'.toSchPseudofunctor ⟶ VT'.toSchPseudofunctor := Φ'
  let eqv' := Φ'''.equivalenceOfIsEquivalence
  let Ψ' : StackInGroupoids.Hom VT' VT' := eqv'.inv
  have hΨ'eq : Ψ'.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Ψ').2 fun T =>
      Bicategory.Equivalence.isEquivalence_inv_app eqv' ⟨op T⟩
  let Φ'' : VT.toSchPseudofunctor ⟶ VT.toSchPseudofunctor := Φ
  let L'' : VT.toSchPseudofunctor ⟶ VT'.toSchPseudofunctor := L
  let ΦL : StackInGroupoids.Hom VT VT' := Φ.vcomp L
  let ΦL' : VT.toSchPseudofunctor ⟶ VT'.toSchPseudofunctor := ΦL
  let u : StackInGroupoids.Hom VT VT' := ΦL.vcomp Ψ'
  let u' : VT.toSchPseudofunctor ⟶ VT'.toSchPseudofunctor := u
  let Ψ'' : VT'.toSchPseudofunctor ⟶ VT'.toSchPseudofunctor := Ψ'
  let e' : Z.toSchPseudofunctor ⟶ Z'.toSchPseudofunctor := e
  have hΦproj' : Φ'' ≫ pV = pV := hΦproj
  have hΦ'proj' : Φ''' ≫ pV' = pV' := hΦ'proj
  have hΦL_def : Φ'' ≫ L'' = ΦL' := rfl
  have huEq : u.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff u).2 fun T => ?_
    have : (Φ.app ⟨op T⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ).1 hΦeq T
    have : (L.app ⟨op T⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).1 hLeq T
    have : (Ψ'.app ⟨op T⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff Ψ').1 hΨ'eq T
    change (((Φ.app ⟨op T⟩).toFunctor ⋙ (L.app ⟨op T⟩).toFunctor) ⋙
      (Ψ'.app ⟨op T⟩).toFunctor).IsEquivalence
    infer_instance
  let η : u' ≫ Φ''' ≅ ΦL' :=
    α_ ΦL' Ψ'' Φ''' ≪≫ Bicategory.whiskerLeftIso ΦL' eqv'.counit ≪≫ ρ_ ΦL'
  let hΦLproj : ΦL' ≫ pV' ≅ pV ≫ e' :=
    α_ Φ'' L'' pV' ≪≫
      Bicategory.whiskerLeftIso Φ'' (eqToIso hLproj) ≪≫
      (α_ Φ'' pV e').symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hΦproj') e'
  let hcomm : u' ≫ pV' ≅ pV ≫ e' :=
    Bicategory.whiskerLeftIso u' (eqToIso hΦ'proj'.symm) ≪≫
      (α_ u' Φ''' pV').symm ≪≫
      Bicategory.whiskerRightIso η pV' ≪≫
      hΦLproj
  have huCart : IsTwoCartesian u pV pV' e :=
    isTwoCartesian_of_isFiberwiseEquiv huEq he hcomm.hom.as fun U => by
      rw [← Pseudofunctor.StrongTrans.isoApp_hom]
      infer_instance
  let hEq1 : map u' ⋙ map pV' = map (u' ≫ Φ''') ⋙ map pV' := by
    rw [map_comp_eq u' Φ''', Functor.assoc, ← map_comp_eq Φ''' pV', hΦ'proj']
  let hEq2 : map ΦL' ⋙ map pV' = map pV ⋙ map e' := by
    rw [← hΦL_def, map_comp_eq Φ'' L'', Functor.assoc, ← map_comp_eq L'' pV', hLproj,
      map_comp_eq pV e', ← Functor.assoc, ← map_comp_eq Φ'' pV, hΦproj']
  let θ : map u ⋙ map pV' ≅ map pV ⋙ map e :=
    eqToIso hEq1 ≪≫
      Functor.isoWhiskerRight (coGrothendieckMapIso η) (map pV') ≪≫
      eqToIso hEq2
  have hθbase : ∀ y, (θ.hom.app y).base = 𝟙 _ := by
    intro y
    have hb_eq : ∀ {F₁ F₂ : VT.toSchPseudofunctor.CoGrothendieck ⥤
          Z'.toSchPseudofunctor.CoGrothendieck}
        (h : F₁ = F₂) (h1 : (F₁.obj y).base = y.base) (h2 : (F₂.obj y).base = y.base),
        ((eqToIso h).hom.app y).base = eqToHom (h1.trans h2.symm) := by
      intro F₁ F₂ h h1 h2
      subst h
      simp
    have hb1 : ((eqToIso hEq1).hom.app y).base = 𝟙 _ := by
      simpa using hb_eq hEq1 rfl rfl
    have hb2 : ((eqToIso hEq2).hom.app y).base = 𝟙 _ := by
      simpa using hb_eq hEq2 rfl rfl
    have hbη : ((map pV').map ((coGrothendieckMapIso η).hom.app y)).base = 𝟙 _ := by
      rw [map_map_base, coGrothendieckMapIso_hom_app]
      rfl
    have hbase_comp : ∀ {a b c : Z'.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c),
        (f ≫ g).base = f.base ≫ g.base := fun _ _ => rfl
    dsimp only [θ, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app]
    rw [hbase_comp, hbase_comp, hb1, hbη, hb2]
    change 𝟙 y.base ≫ 𝟙 y.base ≫ 𝟙 y.base = 𝟙 y.base
    rw [Category.id_comp, Category.id_comp]
  refine ⟨u, huEq, huCart, θ, hθbase, fun y => ?_⟩
  -- Use `cartesianBundleSectionStack_represents_explicit` to avoid unfolding `sec`
  obtain ⟨univStdN, -, -, -, hunivStdN⟩ := cartesianBundleSectionStack_represents_explicit Z N
  obtain ⟨univStdM, -, -, -, hunivStdM⟩ := cartesianBundleSectionStack_represents_explicit Z' M
  have hFM_comp : ∀ {a b c : Z'.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c)
      (v : (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op c)),
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map f.op
        ((M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map g.op v) =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (f ≫ g).op v := fun f g v => by
    rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
  have hFM_eq : ∀ {a b c : Z'.toSchPseudofunctor.CoGrothendieck} (h1 : a = b) (h2 : b = c)
      (v : (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op c)),
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h1).op
        ((M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h2).op v) =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom (h1.trans h2)).op v := by
    rintro a _ _ rfl rfl v
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
  have hFM_eq_id : ∀ {a : Z'.toSchPseudofunctor.CoGrothendieck} (h : a = a)
      (v : (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op a)),
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op v = v := fun _ v => by
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
  have hFN_eq : ∀ {a b c : Z.toSchPseudofunctor.CoGrothendieck} (h1 : a = b) (h2 : b = c)
      (v : (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op c)),
      (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h1).op
        ((N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h2).op v) =
        (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom (h1.trans h2)).op v := by
    rintro a _ _ rfl rfl v
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
  have hFN_eq_id : ∀ {a : Z.toSchPseudofunctor.CoGrothendieck} (h : a = a)
      (v : (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op a)),
      (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op v = v := fun _ v => by
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
  have hunivM_eq : ∀ {a b : VT'.toSchPseudofunctor.CoGrothendieck} (h : a = b),
      univStdM.1 (op a) = (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        (eqToHom (congrArg (map pV').obj h)).op (univStdM.1 (op b)) := by
    rintro a _ rfl
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
  have hunivN_eq : ∀ {a b : VT.toSchPseudofunctor.CoGrothendieck} (h : a = b),
      univStdN.1 (op a) = (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        (eqToHom (congrArg (map pV).obj h)).op (univStdN.1 (op b)) := by
    rintro a _ rfl
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
  let y₁ := (map u').obj y
  let y₂ := (map Φ'').obj y
  obtain ⟨hy₁, hsec₁⟩ := hΦ'sec y₁
  obtain ⟨hz, hsecL⟩ := hLsec y₂
  obtain ⟨hy₂, hsec₂⟩ := hΦsec y
  -- Step 1: `univ'.1 (op y₁) = FM.map _ (univStdM.1 (op ((map (u' ≫ Φ''')).obj y)))`
  have hstep1 : univ'.1 (op y₁) =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom (Functor.congr_obj hEq1 y)).op
        (univStdM.1 (op ((map (u' ≫ Φ''')).obj y))) := by
    have ha := hunivStdM Φ''' y₁
    have h1 := congrArg ((M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hy₁.symm).op) hsec₁
    have h2 : univ'.1 (op y₁) =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hy₁.symm).op
          (cartesianBundleSectionStack_sec M Φ' y₁) := by
      rw [hFM_eq, hFM_eq_id] at h1
      exact h1.symm
    have hobj : (map Φ''').obj y₁ = (map (u' ≫ Φ''')).obj y :=
      (Functor.congr_obj (map_comp_eq u' Φ''') y).symm
    have h4 := hunivM_eq hobj
    rw [h4] at ha
    have hba : cartesianBundleSectionStack_base M Φ''' y₁ = (map pV').obj ((map Φ''').obj y₁) :=
      (cartesianBundleSectionStack_base_eq M Φ''' y₁).trans
        (congrArg (fun G => G.obj y₁) (map_comp_eq Φ''' pV'))
    have h5 : cartesianBundleSectionStack_sec M Φ' y₁ =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom (hba.trans (congrArg (map pV').obj hobj))).op
          (univStdM.1 (op ((map (u' ≫ Φ''')).obj y))) := by
      have ha' := congrArg ((M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hba).op) ha
      have hL := hFM_eq hba (congrArg (map pV').obj hobj) (univStdM.1 (op ((map (u' ≫ Φ''')).obj y)))
      have hR := (hFM_eq hba hba.symm (cartesianBundleSectionStack_sec M Φ''' y₁)).trans
        (hFM_eq_id (hba.trans hba.symm) (cartesianBundleSectionStack_sec M Φ''' y₁))
      exact (hR.symm.trans (ha'.symm.trans hL))
    exact h2.trans ((congrArg _ h5).trans (hFM_eq _ _ _))
  -- Step 2: `univStdM.1 (op ((map (u' ≫ Φ''')).obj y)) = FM.map (map pV' (η y)) (univStdM.1 (op ((map ΦL').obj y)))`
  have hstep2 : univStdM.1 (op ((map (u' ≫ Φ''')).obj y)) =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((map pV').map ((coGrothendieckMapIso η).hom.app y)).op
        (univStdM.1 (op ((map ΦL').obj y))) :=
    (univStdM.2 ((coGrothendieckMapIso η).hom.app y).op).symm
  -- Step 3: `univStdM.1 (op ((map ΦL').obj y)) = FM.map _ (cartesianBundleSectionStack_sec M L y₂)`
  have hbase3 : (map pV').obj ((map ΦL').obj y) = cartesianBundleSectionStack_base M L y₂ := by
    rw [cartesianBundleSectionStack_base_eq, ← hΦL_def, map_comp_eq Φ'' L'', map_comp_eq L'' pV']
    rfl
  have hstep3 : univStdM.1 (op ((map ΦL').obj y)) =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hbase3).op
        (cartesianBundleSectionStack_sec M L y₂) := by
    have ha := hunivStdM L'' y₂
    have hobj : (map ΦL').obj y = (map L'').obj y₂ :=
      Functor.congr_obj (map_comp_eq Φ'' L'') y
    have h4 := hunivM_eq hobj
    exact h4.trans ((congrArg _ ha).trans (hFM_eq (congrArg (map pV').obj hobj) _ _))
  -- Step 4: `cartesianBundleSectionStack_sec N (𝟙 _) y₂ = FN.map _ (univ.1 (op y))`
  have hbase4 : cartesianBundleSectionStack_base N (𝟙 VT.toSchPseudofunctor) y₂ = (map pV).obj y := by
    rw [cartesianBundleSectionStack_base_eq, map_comp_eq, map_id_eq, Functor.id_comp]
    change (map Φ'' ⋙ map pV).obj y = (map pV).obj y
    rw [← map_comp_eq, hΦproj']
  have hstep4 : cartesianBundleSectionStack_sec N (𝟙 VT.toSchPseudofunctor) y₂ =
      (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hbase4).op
        (univ.1 (op y)) := by
    have ha := hunivStdN Φ'' y
    have hb := hunivStdN (𝟙 VT.toSchPseudofunctor) y₂
    have hobj : (map (𝟙 VT.toSchPseudofunctor)).obj y₂ = y₂ :=
      Functor.congr_obj (map_id_eq VT.toSchPseudofunctor) y₂
    have h4 := hunivN_eq hobj
    rw [h4, ha] at hb
    have hba1 : cartesianBundleSectionStack_base N (𝟙 VT.toSchPseudofunctor) y₂ =
        (map pV).obj ((map (𝟙 VT.toSchPseudofunctor)).obj y₂) :=
      (cartesianBundleSectionStack_base_eq N (𝟙 VT.toSchPseudofunctor) y₂).trans
        (congrArg (fun G => G.obj y₂) (map_comp_eq (𝟙 VT.toSchPseudofunctor) pV))
    have hb' := congrArg ((N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hba1).op) hb
    have hR := (hFN_eq hba1 hba1.symm
        (cartesianBundleSectionStack_sec N (𝟙 VT.toSchPseudofunctor) y₂)).trans
      (hFN_eq_id (hba1.trans hba1.symm)
        (cartesianBundleSectionStack_sec N (𝟙 VT.toSchPseudofunctor) y₂))
    have hba2 : cartesianBundleSectionStack_base N Φ'' y = (map pV).obj y₂ :=
      (cartesianBundleSectionStack_base_eq N Φ'' y).trans
        (congrArg (fun G => G.obj y) (map_comp_eq Φ'' pV))
    have hL1 := hFN_eq (congrArg (map pV).obj hobj) hba2.symm
      (cartesianBundleSectionStack_sec N Φ'' y)
    have hL := (congrArg ((N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom hba1).op) hL1).trans
      (hFN_eq hba1 ((congrArg (map pV).obj hobj).trans hba2.symm)
        (cartesianBundleSectionStack_sec N Φ'' y))
    have hsec_eq : cartesianBundleSectionStack_sec N (𝟙 VT.toSchPseudofunctor) y₂ =
        (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom (hbase4.trans hy₂.symm)).op (cartesianBundleSectionStack_sec N Φ y) :=
      hR.symm.trans (hb'.symm.trans hL)
    exact hsec_eq.trans ((congrArg _ hsec₂).trans (hFN_eq _ _ _))
  have hα_nat : ∀ {a b : Z.toSchPseudofunctor.CoGrothendieck} (f : a ⟶ b)
      (v : (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op b)),
      α.hom.app (op a) ((N.obj ⋙ CategoryTheory.forget AddCommGrpCat).map f.op v) =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map ((map e).map f).op
          (α.hom.app (op b) v) :=
    fun f v => congrArg (fun k => k v) (α.hom.naturality f.op)
  let v₀ := α.hom.app (op ((map pV).obj y)) (univ.1 (op y))
  have hchain : univ'.1 (op y₁) =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        (eqToHom (Functor.congr_obj hEq1 y) ≫
          (map pV').map ((coGrothendieckMapIso η).hom.app y) ≫
          eqToHom hbase3 ≫ eqToHom hz ≫ (map e).map (eqToHom hbase4)).op v₀ := by
    have c4 : cartesianBundleSectionStack_sec M L y₂ =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom hz ≫ (map e).map (eqToHom hbase4)).op v₀ := by
      refine hsecL.trans ?_
      rw [hstep4, hα_nat]
      exact hFM_comp (eqToHom hz) ((map e).map (eqToHom hbase4)) v₀
    have c3 : univStdM.1 (op ((map ΦL').obj y)) =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom hbase3 ≫ eqToHom hz ≫ (map e).map (eqToHom hbase4)).op v₀ :=
      hstep3.trans ((congrArg _ c4).trans
        (hFM_comp (eqToHom hbase3) (eqToHom hz ≫ (map e).map (eqToHom hbase4)) v₀))
    have c2 : univStdM.1 (op ((map (u' ≫ Φ''')).obj y)) =
        (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((map pV').map ((coGrothendieckMapIso η).hom.app y) ≫
            eqToHom hbase3 ≫ eqToHom hz ≫ (map e).map (eqToHom hbase4)).op v₀ :=
      hstep2.trans ((congrArg _ c3).trans
        (hFM_comp ((map pV').map ((coGrothendieckMapIso η).hom.app y)) _ v₀))
    exact hstep1.trans ((congrArg _ c2).trans
      (hFM_comp (eqToHom (Functor.congr_obj hEq1 y)) _ v₀))
  refine hchain.trans (congrArg (fun (f : (map u ⋙ map pV').obj y ⟶ (map pV ⋙ map e).obj y) =>
    (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map f.op v₀) ?_)
  have heqToIso_app : ∀ {F₁ F₂ : VT.toSchPseudofunctor.CoGrothendieck ⥤
        Z'.toSchPseudofunctor.CoGrothendieck} (h : F₁ = F₂),
      (eqToIso h).hom.app y = eqToHom (Functor.congr_obj h y) := by
    rintro F₁ _ rfl; rfl
  have hleft :
      eqToHom (Functor.congr_obj hEq1 y) = (eqToIso hEq1).hom.app y :=
    (heqToIso_app hEq1).symm
  have hright :
      eqToHom hbase3 ≫ eqToHom hz ≫ (map e).map (eqToHom hbase4) = (eqToIso hEq2).hom.app y := by
    simp only [eqToHom_map, eqToHom_trans]
    exact (heqToIso_app hEq2).symm
  dsimp only [θ, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app]
  rw [← hleft, ← hright]

/-- Given a fibrewise equivalence `e : Z ⟶ Z'` of Deligne–Mumford stacks, two algebraic vector
bundles `V` on `Z` and `V'` on `Z'`, and an isomorphism `α` between their section presheaves over
`e`, there exists a fibrewise equivalence `u : V.total ⟶ V'.total` forming a 2-Cartesian square
with `V.proj`, `V'.proj`, and `e`, and intertwining `V.universal` with `V'.universal` via `α`. -/
theorem exists_bundleTotal_equiv_of_sectionIso
    {Z Z' : StackInGroupoids.{u}} {hZ : IsDeligneMumford Z} {hZ' : IsDeligneMumford Z'}
    {r : ℕ} {E : StackFiniteLocallyFreeModule Z} {E' : StackFiniteLocallyFreeModule Z'}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection Z hZ r E)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection Z' hZ' r E')
    (e : StackInGroupoids.Hom Z Z') (he : e.IsFiberwiseEquiv)
    (α : (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (map e).op ⋙ (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)) :
    ∃ (u : StackInGroupoids.Hom V.total V'.total),
      u.IsFiberwiseEquiv ∧
      IsTwoCartesian u V.proj V'.proj e ∧
      ∃ θ : map u ⋙ map V'.proj ≅ map V.proj ⋙ map e,
        (∀ y, (θ.hom.app y).base = 𝟙 _) ∧
        ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
          V'.universal.1 (op ((map u).obj y)) =
            (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (θ.hom.app y).op
              (α.hom.app (op ((map V.proj).obj y)) (V.universal.1 (op y))) :=
  exists_sectionStack_equiv_of_presheafIso
    (bundleSectionSheaf Z E) (bundleSectionSheaf Z' E')
    E.carrier.val.presheaf E'.carrier.val.presheaf
    (bundleSectionSheaf_obj Z E) (bundleSectionSheaf_obj Z' E')
    V.universal V.represents V'.universal V'.represents e he α

/-- On a separated Deligne–Mumford stack `Q`, two arrows in `Q.X.CoGrothendieck` from a point over
the normal cone of a closed immersion `i : U ⟶ T` (with `T` affine) to a point `u` over `U`, both
lying over `i.normalConeToBase`, differ by a vertical automorphism of `u`. -/
theorem exists_aut_of_normalCone_arrows {B : Scheme.{u}} (Q : StackOver B)
    (hDM : IsDeligneMumford Q.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {U T : Scheme.{u}} [IsAffine T] (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (u : Q.X.toSchPseudofunctor.CoGrothendieck) (hu : u.base = U)
    (x : Q.X.toSchPseudofunctor.CoGrothendieck) (hx : x.base = i.normalCone)
    (a₁ a₂ : x ⟶ u)
    (ha₁ : a₁.base = eqToHom hx ≫ i.normalConeToBase ≫ eqToHom hu.symm)
    (ha₂ : a₂.base = eqToHom hx ≫ i.normalConeToBase ≫ eqToHom hu.symm) :
    ∃ δ : u ≅ u, δ.hom.base = 𝟙 u.base ∧ a₁ = a₂ ≫ δ.hom := by
  cases u with | mk U₀ uF =>
  cases x with | mk C₀ xF =>
  dsimp only at hu hx
  subst hu hx
  cases a₁ with | mk b₁ f₁ =>
  cases a₂ with | mk b₂ f₂ =>
  dsimp only at ha₁ ha₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ha₁ ha₂
  subst ha₁ ha₂
  let F := Q.X.toSchPseudofunctor
  let π : i.normalCone ⟶ U₀ := i.normalConeToBase
  have := Q.X.isGroupoid i.normalCone
  have := Q.X.isGroupoid U₀
  let γ : (F.map π.op.toLoc).toFunctor.obj uF ⟶ (F.map π.op.toLoc).toFunctor.obj uF :=
    inv f₂ ≫ f₁
  obtain ⟨s, hs⟩ := HodgeAtoms.exists_section_normalConeToBase i
  let e_su : (F.map s.op.toLoc).toFunctor.obj ((F.map π.op.toLoc).toFunctor.obj uF) ≅ uF :=
    (Cat.Hom.toNatIso (F.mapComp π.op.toLoc s.op.toLoc)).symm.app uF ≪≫
      eqToIso (congrArg (fun k : U₀ ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF) hs) ≪≫
      (Cat.Hom.toNatIso (F.mapId ⟨op U₀⟩)).app uF
  let θ₀ : uF ⟶ uF := e_su.inv ≫ (F.map s.op.toLoc).toFunctor.map γ ≫ e_su.hom
  have hθ₀_pull : (F.map π.op.toLoc).toFunctor.map θ₀ = γ := by
    let η : (F.map π.op.toLoc).toFunctor.obj uF ⟶ (F.map π.op.toLoc).toFunctor.obj uF :=
      γ ≫ inv ((F.map π.op.toLoc).toFunctor.map θ₀)
    obtain ⟨O, hOclosed, hO⟩ := dmStackAut_trivialLocus_isClosed Q hDM hSep η
    have hs_eq : (F.map s.op.toLoc).toFunctor.map ((F.map π.op.toLoc).toFunctor.map θ₀) =
        (F.map s.op.toLoc).toFunctor.map γ := by
      have hnat : (F.map s.op.toLoc).toFunctor.map ((F.map π.op.toLoc).toFunctor.map θ₀) ≫
            e_su.hom = e_su.hom ≫ θ₀ := by
        have h1 : (F.map s.op.toLoc).toFunctor.map ((F.map π.op.toLoc).toFunctor.map θ₀) ≫
              (Cat.Hom.toNatIso (F.mapComp π.op.toLoc s.op.toLoc)).symm.hom.app uF =
            (Cat.Hom.toNatIso (F.mapComp π.op.toLoc s.op.toLoc)).symm.hom.app uF ≫
              (F.map (s ≫ π).op.toLoc).toFunctor.map θ₀ :=
          ((Cat.Hom.toNatIso (F.mapComp π.op.toLoc s.op.toLoc)).symm.hom).naturality θ₀
        have h2 : (F.map (s ≫ π).op.toLoc).toFunctor.map θ₀ ≫
              (eqToIso (congrArg (fun k : U₀ ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF) hs)).hom =
            (eqToIso (congrArg (fun k : U₀ ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF) hs)).hom ≫
              (F.map (𝟙 U₀).op.toLoc).toFunctor.map θ₀ := by
          have hgen : ∀ (k₁ k₂ : U₀ ⟶ U₀) (hk : k₁ = k₂),
              (F.map k₁.op.toLoc).toFunctor.map θ₀ ≫
                (eqToIso (congrArg (fun k : U₀ ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF) hk)).hom =
              (eqToIso (congrArg (fun k : U₀ ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF) hk)).hom ≫
                (F.map k₂.op.toLoc).toFunctor.map θ₀ := by
            rintro _ _ rfl; simp
          exact hgen (s ≫ π) (𝟙 U₀) hs
        have h3 : (F.map (𝟙 U₀).op.toLoc).toFunctor.map θ₀ ≫
              (Cat.Hom.toNatIso (F.mapId ⟨op U₀⟩)).hom.app uF =
            (Cat.Hom.toNatIso (F.mapId ⟨op U₀⟩)).hom.app uF ≫ θ₀ :=
          (Cat.Hom.toNatIso (F.mapId ⟨op U₀⟩)).hom.naturality θ₀
        let a := (Cat.Hom.toNatIso (F.mapComp π.op.toLoc s.op.toLoc)).symm.hom.app uF
        let b := (eqToIso (congrArg (fun k : U₀ ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF) hs)).hom
        let c := (Cat.Hom.toNatIso (F.mapId ⟨op U₀⟩)).hom.app uF
        change (F.map s.op.toLoc).toFunctor.map ((F.map π.op.toLoc).toFunctor.map θ₀) ≫
            (a ≫ b ≫ c) = (a ≫ b ≫ c) ≫ θ₀
        calc (F.map s.op.toLoc).toFunctor.map ((F.map π.op.toLoc).toFunctor.map θ₀) ≫ (a ≫ b ≫ c)
            = ((F.map s.op.toLoc).toFunctor.map ((F.map π.op.toLoc).toFunctor.map θ₀) ≫ a) ≫
                (b ≫ c) := by simp only [Category.assoc]
          _ = (a ≫ (F.map (s ≫ π).op.toLoc).toFunctor.map θ₀) ≫ (b ≫ c) := by rw [h1]
          _ = a ≫ ((F.map (s ≫ π).op.toLoc).toFunctor.map θ₀ ≫ b) ≫ c := by
                simp only [Category.assoc]
          _ = a ≫ (b ≫ (F.map (𝟙 U₀).op.toLoc).toFunctor.map θ₀) ≫ c := by rw [h2]
          _ = a ≫ b ≫ ((F.map (𝟙 U₀).op.toLoc).toFunctor.map θ₀ ≫ c) := by
                simp only [Category.assoc]
          _ = a ≫ b ≫ (c ≫ θ₀) := by rw [h3]
          _ = (a ≫ b ≫ c) ≫ θ₀ := by simp only [Category.assoc]
      have h4 : e_su.hom ≫ θ₀ = (F.map s.op.toLoc).toFunctor.map γ ≫ e_su.hom := by
        dsimp only [θ₀]
        rw [← Category.assoc, e_su.hom_inv_id, Category.id_comp]
      exact (cancel_mono e_su.hom).1 (hnat.trans h4)
    have hηs : (F.map s.op.toLoc).toFunctor.map η = 𝟙 _ := by
      dsimp only [η]
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_inv]
      refine (cancel_mono ((F.map s.op.toLoc).toFunctor.map
        ((F.map π.op.toLoc).toFunctor.map θ₀))).1 ?_
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp, hs_eq]
    have hOtop : O = ⊤ :=
      HodgeAtoms.eq_top_of_isClosed_of_range_subset i s hs O hOclosed ((hO U₀ s).1 hηs)
    have hηid : (F.map (𝟙 i.normalCone).op.toLoc).toFunctor.map η = 𝟙 _ :=
      (hO i.normalCone (𝟙 i.normalCone)).2 (by rw [hOtop]; exact Set.subset_univ _)
    have hη_eq : η = 𝟙 _ := by
      have hn := (Cat.Hom.toNatIso (F.mapId ⟨op i.normalCone⟩)).hom.naturality η
      change (F.map (𝟙 i.normalCone).op.toLoc).toFunctor.map η ≫
          (Cat.Hom.toNatIso (F.mapId ⟨op i.normalCone⟩)).hom.app _ =
        (Cat.Hom.toNatIso (F.mapId ⟨op i.normalCone⟩)).hom.app _ ≫ η at hn
      rw [hηid, Category.id_comp] at hn
      exact (cancel_epi ((Cat.Hom.toNatIso (F.mapId ⟨op i.normalCone⟩)).hom.app _)).1
        (hn.symm.trans (Category.comp_id _).symm)
    have hγeq := congrArg (· ≫ (F.map π.op.toLoc).toFunctor.map θ₀) hη_eq
    simp only [η, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp] at hγeq
    exact hγeq.symm
  let δ : (⟨U₀, uF⟩ : F.CoGrothendieck) ≅ ⟨U₀, uF⟩ := (ι F U₀).mapIso (asIso θ₀)
  refine ⟨δ, rfl, ?_⟩
  refine Hom.ext _ _ (Category.comp_id π).symm ?_
  change f₁ = (f₂ ≫ (F.map π.op.toLoc).toFunctor.map
      (θ₀ ≫ (F.mapId ⟨op U₀⟩).inv.toNatTrans.app uF) ≫
    (F.mapComp (𝟙 U₀).op.toLoc π.op.toLoc).inv.toNatTrans.app uF) ≫ eqToHom _
  have hcomp_id : (F.map π.op.toLoc).toFunctor.map ((F.mapId ⟨op U₀⟩).inv.toNatTrans.app uF) ≫
      (F.mapComp (𝟙 U₀).op.toLoc π.op.toLoc).inv.toNatTrans.app uF ≫
      eqToHom (congrArg (fun k : i.normalCone ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF)
        (Category.comp_id π)) = 𝟙 ((F.map π.op.toLoc).toFunctor.obj uF) := by
    have h1 : (⟨π, f₂⟩ : (⟨i.normalCone, xF⟩ : F.CoGrothendieck) ⟶ ⟨U₀, uF⟩) ≫
        (ι F U₀).map (𝟙 uF) = ⟨π, f₂⟩ := by
      rw [(ι F U₀).map_id, Category.comp_id]
    have h2 : (f₂ ≫ (F.map π.op.toLoc).toFunctor.map
          (𝟙 uF ≫ (F.mapId ⟨op U₀⟩).inv.toNatTrans.app uF) ≫
        (F.mapComp (𝟙 U₀).op.toLoc π.op.toLoc).inv.toNatTrans.app uF) ≫
        eqToHom (congrArg (fun k : i.normalCone ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF)
          (Category.comp_id π)) = f₂ := by
      have hc : (f₂ ≫ (F.map π.op.toLoc).toFunctor.map
            (𝟙 uF ≫ (F.mapId ⟨op U₀⟩).inv.toNatTrans.app uF) ≫
          (F.mapComp (𝟙 U₀).op.toLoc π.op.toLoc).inv.toNatTrans.app uF) =
          f₂ ≫ eqToHom (congrArg (fun k : i.normalCone ⟶ U₀ => (F.map k.op.toLoc).toFunctor.obj uF)
            (Category.comp_id π).symm) := Hom.congr h1
      rw [hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [Category.id_comp] at h2
    simp only [Category.assoc] at h2
    exact (cancel_epi f₂).1 (h2.trans (Category.comp_id f₂).symm)
  rw [CategoryTheory.Functor.map_comp, hθ₀_pull]
  simp only [Category.assoc]
  rw [hcomp_id, Category.comp_id]
  simp [γ]

end HodgeAtoms.Stack
