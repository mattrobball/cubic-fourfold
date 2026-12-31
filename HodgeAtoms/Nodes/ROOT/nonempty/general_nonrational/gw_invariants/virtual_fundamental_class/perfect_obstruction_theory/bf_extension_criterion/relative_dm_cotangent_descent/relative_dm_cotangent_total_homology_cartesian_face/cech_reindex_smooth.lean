module

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Fintype.Card
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a representable smooth morphism along an arbitrary morphism of
groupoid-valued pseudofunctors is representable smooth. -/
private theorem isRepresentableSmooth_twoFiberProduct_fst {X Y Y' : SchPseudofunctor.{u}}
    {f : X.StrongTrans Y} (hf : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (hY' : IsGroupoidValued Y') (g : Y'.StrongTrans Y) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f) := by
  obtain ⟨hX, _, ht⟩ := (isRepresentableWith_iff _).mp hf
  refine (isRepresentableWith_iff _).mpr ⟨?_, hY', fun T t => ?_⟩
  · intro T
    refine ⟨fun {x y} k => ?_⟩
    exact (CategoricalPullback.isIso_iff _ _ k).mpr
      ⟨(hY' T).all_isIso k.fst, (hX T).all_isIso k.snd⟩
  · obtain ⟨R, hR⟩ := ht T (t.vcomp g)
    let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g f
    let s := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} π t
    let p := TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f t
    let r := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (t.vcomp g) f
    let σ := s ≫ p ≫ r
    let _ : ∀ b, (σ.app b).toFunctor.IsEquivalence := fun b =>
      @Functor.isEquivalence_trans _ _ _ _ _ _ (s.app b).toFunctor
        ((p.app b).toFunctor ⋙ (r.app b).toFunctor)
        (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} π t b)
        (@Functor.isEquivalence_trans _ _ _ _ _ _ (p.app b).toFunctor (r.app b).toFunctor
          (TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u}
            g f t b)
          (TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} (t.vcomp g) f b))
    let e := σ.equivalenceOfIsEquivalence
    let R' : SpaceRep π t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ (e.inv.app ⟨b⟩).toFunctor
        isEquivalence := fun b => by
          have := R.isEquivalence b
          have : (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := by
            rw [σ.equivalenceOfIsEquivalence_inv_app]
            exact (σ.app ⟨b⟩).toFunctor.asEquivalence.isEquivalence_inverse
          exact Functor.isEquivalence_trans _ _
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) _ ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (Cat.Hom.toNatIso (e.inv.naturality u.toLoc)) ≪≫
            (Functor.associator _ _ _).symm }
    have hbase : R'.toBase = R.toBase := by
      ext b x
      have k : (σ.app ⟨b⟩).toFunctor.obj (R'.objOf x) ⟶ R.objOf x :=
        (e.counit.hom.as.app ⟨b⟩).toNatTrans.app (R.objOf x)
      have kt : (R'.objOf x).snd ⟶ (R.objOf x).snd := k.snd
      exact (R'.toBase_app b x).trans
        ((Pseudofunctor.ofPresheaf.eq_of_hom kt).trans (R.toBase_app b x).symm)
    exact ⟨R', hbase.symm ▸ hR⟩

/-- For any functor `T : B ⥤ A` and index `i₀ : I`, dropping `i₀` induces an equivalence from
the categorical pullback `A ×_{(I → A)} (I → B)` to `(A ×_{(I' → A)} (I' → B)) ×_A B`. -/
private theorem relativeCechReindex_subtype_fiber_isEquivalence
    (A B : Type (u + 1)) [Category.{u} A] [Category.{u} B] (T : B ⥤ A)
    {I : Type} (i₀ : I) :
    let I' := {i : I // i ≠ i₀}
    let diag (K : Type) : A ⥤ (K → A) := 𝟭 A ⋙ Functor.pi' (fun _ : K => 𝟭 A)
    let pow (K : Type) : (K → B) ⥤ (K → A) := Functor.pi (fun _ : K => T)
    let C_I := CategoricalPullback (diag I) (pow I)
    let C_I' := CategoricalPullback (diag I') (pow I')
    let pI' : C_I' ⥤ A := CategoricalPullback.π₁ (diag I') (pow I')
    let drop : C_I ⥤ C_I' :=
      { obj := fun z =>
          ⟨z.fst, fun i => z.snd i.1,
            { hom := fun i => z.iso.hom i.1
              inv := fun i => z.iso.inv i.1
              hom_inv_id := funext fun i => congrFun z.iso.hom_inv_id i.1
              inv_hom_id := funext fun i => congrFun z.iso.inv_hom_id i.1 }⟩
        map := fun m =>
          { fst := m.fst
            snd := fun i => m.snd i.1
            w := funext fun i => congrFun m.w i.1 }
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let F : C_I ⥤ CategoricalPullback pI' T :=
      { obj := fun z =>
          ⟨drop.obj z, z.snd i₀,
            { hom := z.iso.hom i₀
              inv := z.iso.inv i₀
              hom_inv_id := congrFun z.iso.hom_inv_id i₀
              inv_hom_id := congrFun z.iso.inv_hom_id i₀ }⟩
        map := fun m =>
          { fst := drop.map m
            snd := m.snd i₀
            w := congrFun m.w i₀ }
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    F.IsEquivalence := by
  classical
  intro I' diag pow C_I C_I' pI' drop F
  have hFaithful : F.Faithful := ⟨fun {z₁ z₂} {m₁ m₂} h => by
    apply CategoricalPullback.hom_ext
    · exact congrArg (fun k => k.fst.fst) h
    · funext i
      by_cases hi : i = i₀
      · subst hi
        exact congrArg CategoricalPullback.Hom.snd h
      · exact congrFun (congrArg (fun k => k.fst.snd) h) ⟨i, hi⟩⟩
  have hFull : F.Full := ⟨fun {z₁ z₂} m => by
    refine ⟨{
      fst := m.fst.fst
      snd := fun i =>
        if h : i = i₀ then
          eqToHom (by rw [h]) ≫ m.snd ≫ eqToHom (by rw [h])
        else
          m.fst.snd ⟨i, h⟩
      w := funext fun i => by
        by_cases h : i = i₀
        · subst h
          change m.fst.fst ≫ z₂.iso.hom i = z₁.iso.hom i ≫ T.map (if h' : i = i then _ else _)
          simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
          exact m.w
        · change m.fst.fst ≫ z₂.iso.hom i = z₁.iso.hom i ≫ T.map (if h' : i = i₀ then _ else _)
          simp only [h, ↓reduceDIte]
          exact congrFun m.fst.w ⟨i, h⟩ }, ?_⟩
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · rfl
      · funext i
        change (if h : i.1 = i₀ then _ else _) = m.fst.snd i
        simp only [i.2, ↓reduceDIte]
        rfl
    · change (if h : i₀ = i₀ then _ else _) = m.snd
      simp⟩
  have hEssSurj : F.EssSurj := ⟨fun w => by
    let z : C_I :=
      ⟨w.fst.fst,
       fun i => if h : i = i₀ then w.snd else w.fst.snd ⟨i, h⟩,
       { hom := fun i =>
           if h : i = i₀ then
             w.iso.hom ≫ T.map
               (eqToHom (show w.snd = (if h' : i = i₀ then w.snd else w.fst.snd ⟨i, h'⟩) by simp [h]))
           else
             w.fst.iso.hom ⟨i, h⟩ ≫ T.map
               (eqToHom (show w.fst.snd ⟨i, h⟩ = (if h' : i = i₀ then w.snd else w.fst.snd ⟨i, h'⟩) by simp [h]))
         inv := fun i =>
           if h : i = i₀ then
             T.map
               (eqToHom (show (if h' : i = i₀ then w.snd else w.fst.snd ⟨i, h'⟩) = w.snd by simp [h])) ≫
               w.iso.inv
           else
             T.map
               (eqToHom (show (if h' : i = i₀ then w.snd else w.fst.snd ⟨i, h'⟩) = w.fst.snd ⟨i, h⟩ by simp [h])) ≫
               w.fst.iso.inv ⟨i, h⟩
         hom_inv_id := funext fun i => by
           by_cases h : i = i₀
           · change (if h' : i = i₀ then _ else _) ≫ (if h' : i = i₀ then _ else _) = 𝟙 _
             simp only [h, ↓reduceDIte]
             change (w.iso.hom ≫ T.map (eqToHom _)) ≫ (T.map (eqToHom _) ≫ w.iso.inv) =
               𝟙 (pI'.obj w.fst)
             rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, eqToHom_trans,
               eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, w.iso.hom_inv_id]
           · change (if h' : i = i₀ then _ else _) ≫ (if h' : i = i₀ then _ else _) = 𝟙 _
             simp only [h, ↓reduceDIte, Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
               eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
             exact congrFun w.fst.iso.hom_inv_id ⟨i, h⟩
         inv_hom_id := funext fun i => by
           by_cases h : i = i₀
           · change (if h' : i = i₀ then _ else _) ≫ (if h' : i = i₀ then _ else _) = 𝟙 _
             simp only [h, ↓reduceDIte]
             change (T.map (eqToHom _) ≫ w.iso.inv) ≫ (w.iso.hom ≫ T.map (eqToHom _)) = 𝟙 _
             rw [Category.assoc, reassoc_of% w.iso.inv_hom_id, ← CategoryTheory.Functor.map_comp,
               eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
           · change (if h' : i = i₀ then _ else _) ≫ (if h' : i = i₀ then _ else _) = 𝟙 _
             have hi : w.fst.iso.inv ⟨i, h⟩ ≫ w.fst.iso.hom ⟨i, h⟩ = 𝟙 _ :=
               congrFun w.fst.iso.inv_hom_id ⟨i, h⟩
             simp only [h, ↓reduceDIte, Category.assoc, reassoc_of% hi,
               ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
               CategoryTheory.Functor.map_id]
             rfl }⟩
    refine ⟨z, ⟨{
      hom :=
        { fst :=
            { fst := 𝟙 w.fst.fst
              snd := fun i => eqToHom (show (if h : i.1 = i₀ then w.snd else w.fst.snd ⟨i.1, h⟩) =
                  w.fst.snd i by simp [i.2])
              w := funext fun i => by
                change 𝟙 _ ≫ w.fst.iso.hom i =
                  (if h : i.1 = i₀ then _ else _) ≫ T.map (eqToHom _)
                simp only [i.2, ↓reduceDIte, Category.id_comp, Category.assoc,
                  ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
                  CategoryTheory.Functor.map_id]
                exact (Category.comp_id _).symm }
          snd := eqToHom (show (if h : i₀ = i₀ then w.snd else w.fst.snd ⟨i₀, h⟩) = w.snd by simp)
          w := by
            change 𝟙 (pI'.obj w.fst) ≫ w.iso.hom =
              (if h : i₀ = i₀ then _ else _) ≫ T.map (eqToHom _)
            simp only [↓reduceDIte]
            change 𝟙 (pI'.obj w.fst) ≫ w.iso.hom =
              (w.iso.hom ≫ T.map (eqToHom _)) ≫ T.map (eqToHom _)
            rw [Category.id_comp, Category.assoc, ← CategoryTheory.Functor.map_comp,
              eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] }
      inv :=
        { fst :=
            { fst := 𝟙 w.fst.fst
              snd := fun i => eqToHom (show w.fst.snd i =
                  (if h : i.1 = i₀ then w.snd else w.fst.snd ⟨i.1, h⟩) by simp [i.2])
              w := funext fun i => by
                change 𝟙 _ ≫ (if h : i.1 = i₀ then _ else _) =
                  w.fst.iso.hom i ≫ T.map (eqToHom _)
                simp only [i.2, ↓reduceDIte, Category.id_comp]
                rfl }
          snd := eqToHom (show w.snd = (if h : i₀ = i₀ then w.snd else w.fst.snd ⟨i₀, h⟩) by simp)
          w := by
            change 𝟙 (pI'.obj w.fst) ≫ (if h : i₀ = i₀ then _ else _) =
              w.iso.hom ≫ T.map (eqToHom _)
            simp only [↓reduceDIte]
            change 𝟙 (pI'.obj w.fst) ≫ w.iso.hom ≫ T.map (eqToHom _) =
              w.iso.hom ≫ T.map (eqToHom _)
            exact Category.id_comp _ }
      hom_inv_id := by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact Category.id_comp _
          · funext i
            have h1 : (if h : i.1 = i₀ then w.snd else w.fst.snd ⟨i.1, h⟩) = w.fst.snd i := by
              simp [i.2]
            exact (eqToHom_trans h1 h1.symm).trans (eqToHom_refl _ _)
        · have h0 : (if h : i₀ = i₀ then w.snd else w.fst.snd ⟨i₀, h⟩) = w.snd := by simp
          exact (eqToHom_trans h0 h0.symm).trans (eqToHom_refl _ _)
      inv_hom_id := by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact Category.id_comp _
          · funext i
            have h1 : (if h : i.1 = i₀ then w.snd else w.fst.snd ⟨i.1, h⟩) = w.fst.snd i := by
              simp [i.2]
            exact (eqToHom_trans h1.symm h1).trans (eqToHom_refl _ _)
        · have h0 : (if h : i₀ = i₀ then w.snd else w.fst.snd ⟨i₀, h⟩) = w.snd := by simp
          exact (eqToHom_trans h0.symm h0).trans (eqToHom_refl _ _) }⟩⟩⟩
  exact ⟨hFaithful, hFull, hEssSurj⟩

set_option backward.isDefEq.respectTransparency false in
/-- Dropping one index `i₀` from `relativeCechLevel I (𝟙 G) t` exhibits it as equivalent to
the 2-fibre product of `relativeCechLevel { i // i ≠ i₀ } (𝟙 G) t` with `H` over `G`,
intertwining the reindexing map with the first projection. -/
private theorem relativeCechReindex_subtype_equiv
    (G H : SchPseudofunctor.{u}) (t : H ⟶ G) {I : Type} (i₀ : I) :
    let I' := {i : I // i ≠ i₀}
    let L_I := relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I (𝟙 G) t
    let L_I' := relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I' (𝟙 G) t
    let pI' : L_I' ⟶ G :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (𝟙 G ≫ relativeCechPowerDiagonal I' G) (relativeCechPowerHom I' t)
    ∃ (e : L_I ≌ TauCeti.Stack.twoFiberProduct.{u + 1, u} pI' t),
      Nonempty (e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pI' t ≅
        relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) Subtype.val (𝟙 G) t) := by
  classical
  intro I' L_I L_I' pI'
  let drop : L_I ⟶ L_I' :=
    relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) Subtype.val (𝟙 G) t
  let coord₀ : L_I ⟶ H :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (𝟙 G ≫ relativeCechPowerDiagonal I G)
      (relativeCechPowerHom I t) ≫
    { app := fun b => Functor.toCatHom
        { obj := fun x => x i₀
          map := fun m => m i₀
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      naturality := fun _ => Iso.refl _
      naturality_naturality := fun {a₀ b₀ u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 u := Subsingleton.elim _ _
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        ext x; rfl
      naturality_id := fun a₀ => by
        ext x
        change 𝟙 _ ≫ (H.mapId a₀).hom.toNatTrans.app (x i₀) =
          (((H.comp (catPower I)).mapId a₀).hom.toNatTrans.app x) i₀ ≫ 𝟙 _ ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id, catPower]
        exact (Category.comp_id _).symm
      naturality_comp := fun {a₀ b₀ c₀} u v => by
        ext x
        change 𝟙 _ ≫ (H.mapComp u v).hom.toNatTrans.app (x i₀) =
          (((H.comp (catPower I)).mapComp u v).hom.toNatTrans.app x) i₀ ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (H.map v).toFunctor.map (𝟙 _) ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        rw [Pseudofunctor.comp_mapComp]
        simp only [PrelaxFunctor.map₂Iso_hom, Iso.trans_hom, Cat.Hom₂.comp_app]
        have h1 : (((catPower I).map₂ (H.mapComp u v).hom).toNatTrans.app x ≫
            ((catPower I).mapComp (H.map u) (H.map v)).hom.toNatTrans.app x) i₀ =
          (H.mapComp u v).hom.toNatTrans.app (x i₀) ≫ 𝟙 _ := rfl
        rw [h1, Category.comp_id, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm }
  let eCell : drop ≫ pI' ≅ coord₀ ≫ t :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (NatIso.ofComponents
        (fun z =>
          { hom := z.iso.hom i₀
            inv := z.iso.inv i₀
            hom_inv_id := congrFun z.iso.hom_inv_id i₀
            inv_hom_id := congrFun z.iso.inv_hom_id i₀ })
        (fun {z₁ z₂} m => congrFun m.w i₀)))
      (fun {W V} u => by
        apply Cat.Hom₂.ext
        ext z
        have hα : ((((𝟙 G ≫ relativeCechPowerDiagonal I G).naturality u).hom.toNatTrans.app z.fst) i₀) =
            𝟙 _ := by
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
          let y₀ := (G.map u).toFunctor.obj z.fst
          change (𝟙 y₀ ≫ 𝟙 y₀) ≫ 𝟙 y₀ = 𝟙 y₀
          simp
        have hβinv : (((relativeCechPowerHom I t).naturality u).inv.toNatTrans.app z.snd) i₀ =
            (t.naturality u).inv.toNatTrans.app (z.snd i₀) := rfl
        have hcoord : ((coord₀ ≫ t).naturality u).hom.toNatTrans.app z =
            (t.naturality u).hom.toNatTrans.app (z.snd i₀) := by
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
          have hc : (coord₀.naturality u).hom.toNatTrans.app z = 𝟙 _ := by
            rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
            let y₀ := (L_I.map u ≫ coord₀.app V).toFunctor.obj z
            change 𝟙 y₀ ≫ 𝟙 y₀ = 𝟙 y₀
            exact Category.id_comp _
          change (t.app V).toFunctor.map ((coord₀.naturality u).hom.toNatTrans.app z) ≫
            (t.naturality u).hom.toNatTrans.app (z.snd i₀) = _
          rw [hc, CategoryTheory.Functor.map_id, Category.id_comp]
        have hdrop : ((drop ≫ pI').naturality u).hom.toNatTrans.app z = 𝟙 _ := by
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
          let y₀ := (L_I.map u ≫ (drop ≫ pI').app V).toFunctor.obj z
          change 𝟙 y₀ ≫ 𝟙 y₀ = 𝟙 y₀
          exact Category.id_comp _
        have hinv : (t.naturality u).inv.toNatTrans.app (z.snd i₀) ≫
            (t.naturality u).hom.toNatTrans.app (z.snd i₀) = 𝟙 _ :=
          congrArg (fun k => (Cat.Hom₂.toNatTrans k).app (z.snd i₀)) (t.naturality u).inv_hom_id
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        change (((((𝟙 G ≫ relativeCechPowerDiagonal I G).naturality u).hom.toNatTrans.app z.fst) i₀ ≫
            (G.map u).toFunctor.map (z.iso.hom i₀) ≫
            (((relativeCechPowerHom I t).naturality u).inv.toNatTrans.app z.snd) i₀) ≫
            ((coord₀ ≫ t).naturality u).hom.toNatTrans.app z) =
          ((drop ≫ pI').naturality u).hom.toNatTrans.app z ≫
            (G.map u).toFunctor.map (z.iso.hom i₀)
        rw [hα, hβinv, hcoord, hdrop, Category.id_comp, Category.id_comp, Category.assoc, hinv]
        exact Category.comp_id _)
  let Ψ : L_I ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} pI' t :=
    twoFibreProductLift.{u, u + 1} pI' t drop coord₀ eCell
  have hΨeq : ∀ W, (Ψ.app W).toFunctor.IsEquivalence := by
    intro W
    have hF := relativeCechReindex_subtype_fiber_isEquivalence
      (G.obj W) (H.obj W) (t.app W).toFunctor i₀
    refine @Functor.isEquivalence_of_iso _ _ _ _ _ _ (NatIso.ofComponents
      (fun z => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change 𝟙 _ ≫ z.iso.hom i₀ = z.iso.hom i₀ ≫ (t.app W).toFunctor.map (𝟙 _)
        rw [Category.id_comp, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm))
      (fun {z₁ z₂} m => by
        apply CategoricalPullback.hom_ext
        · apply CategoricalPullback.hom_ext
          · exact (Category.comp_id _).trans (Category.id_comp _).symm
          · funext i
            exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)) hF
  exact ⟨Ψ.equivalenceOfIsEquivalence,
    ⟨by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom]
      exact twoFibreProductLift_fstIso.{u, u + 1} pI' t drop coord₀ eCell⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Dropping one index `i₀` from a Čech level of a smooth atlas is representable smooth:
the level is fiberwise equivalent to the 2-fibre product of the smaller level with the
atlas over `X`. -/
private theorem relativeCechReindex_subtype_smooth {X : StackInGroupoids.{u}}
    (a : SmoothAtlas X.toSchPseudofunctor) {I : Type} (i₀ : I) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (Subtype.val : {i : I // i ≠ i₀} → I) (𝟙 X.toSchPseudofunctor) a.map) := by
  let I' := {i : I // i ≠ i₀}
  let L_I' := relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
    I' (𝟙 X.toSchPseudofunctor) a.map
  let pI' : L_I' ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (𝟙 X.toSchPseudofunctor ≫ relativeCechPowerDiagonal I' X.toSchPseudofunctor)
      (relativeCechPowerHom I' a.map)
  have hGroupoid : IsGroupoidValued L_I' := by
    intro T
    refine ⟨fun {x y} m => (CategoricalPullback.isIso_iff _ _ m).mpr
      ⟨(X.isGroupoid T).all_isIso m.fst, ?_⟩⟩
    have hinv : ∀ i : I', IsIso (m.snd i) := fun i =>
      ((schemeStack a.U).isGroupoid T).all_isIso (m.snd i)
    exact ⟨⟨fun i => inv (m.snd i), funext fun i => IsIso.hom_inv_id (m.snd i),
      funext fun i => IsIso.inv_hom_id (m.snd i)⟩⟩
  obtain ⟨e, ⟨hIso⟩⟩ := relativeCechReindex_subtype_equiv X.toSchPseudofunctor
    (schemeStack a.U).toSchPseudofunctor a.map i₀
  have hFstSmooth : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pI' a.map) :=
    isRepresentableSmooth_twoFiberProduct_fst a.isSmooth hGroupoid pI'
  have h1 := IsRepresentableWith.comp_equivalence e hFstSmooth
  exact isRepresentableWith_of_iso hIso h1

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Reindexing a Čech level of a smooth atlas along any injective map of finite index sets
is representable smooth. -/
theorem relativeCechReindex_smooth {X : StackInGroupoids.{u}}
    (a : SmoothAtlas X.toSchPseudofunctor) :
    ∀ (k : ℕ) {I J : Type} [Fintype I] [Fintype J] (r : J → I),
      Function.Injective r →
      (Finset.univ.filter fun i : I => ¬ ∃ j : J, r j = i).card = k →
      IsRepresentableWith (HoldsViaSome @Smooth)
        (relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
          r (𝟙 X.toSchPseudofunctor) a.map) := by
  have hEtaleToSmooth : ∀ {A B : SchPseudofunctor.{u}} {g : A.StrongTrans B},
      IsRepresentableWith (HoldsViaSome @Etale) g →
      IsRepresentableWith (HoldsViaSome @Smooth) g := by
    intro A B g hg
    obtain ⟨hA, hB, hrep⟩ := hg
    refine ⟨hA, hB, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hrep T t
    obtain ⟨e, he⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨e, ?_⟩⟩
    have : Etale (yoneda.preimage (e.a ≫ R.toBase)) := he
    exact AlgebraicGeometry.Etale.instSmooth _
  have hGroupoid : ∀ (K : Type), IsGroupoidValued
      (relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u})
        K (𝟙 X.toSchPseudofunctor) a.map) := by
    intro K T
    refine ⟨fun {x y} m => (CategoricalPullback.isIso_iff _ _ m).mpr
      ⟨(X.isGroupoid T).all_isIso m.fst, ?_⟩⟩
    have hinv : ∀ i : K, IsIso (m.snd i) := fun i =>
      ((schemeStack a.U).isGroupoid T).all_isIso (m.snd i)
    exact ⟨⟨fun i => inv (m.snd i), funext fun i => IsIso.hom_inv_id (m.snd i),
      funext fun i => IsIso.inv_hom_id (m.snd i)⟩⟩
  intro k
  induction k with
  | zero =>
    intro I J _ _ r hr_inj hcard
    have hr_surj : Function.Surjective r := by
      intro i
      by_contra h
      have hmem : i ∈ Finset.univ.filter (fun i : I => ¬ ∃ j : J, r j = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      have hpos : 0 < (Finset.univ.filter fun i : I => ¬ ∃ j : J, r j = i).card :=
        Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    let e : J ≃ I := Equiv.ofBijective r ⟨hr_inj, hr_surj⟩
    let F := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
      r (𝟙 X.toSchPseudofunctor) a.map
    let G := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
      e.symm (𝟙 X.toSchPseudofunctor) a.map
    have hEq1 : e.symm ∘ r = id := funext fun j => e.symm_apply_apply j
    have hEq2 : r ∘ e.symm = id := funext fun i => e.apply_symm_apply i
    let unit : 𝟙 _ ≅ F ≫ G :=
      (relativeCechReindexId I (𝟙 X.toSchPseudofunctor) a.map).symm ≪≫
      eqToIso (congrArg (fun m => relativeCechReindex.{u + 1, u, u, u + 1}
        (C := Scheme.{u}) m (𝟙 X.toSchPseudofunctor) a.map) hEq2.symm) ≪≫
      relativeCechReindexComp r e.symm (𝟙 X.toSchPseudofunctor) a.map
    let counit : G ≫ F ≅ 𝟙 _ :=
      (relativeCechReindexComp e.symm r (𝟙 X.toSchPseudofunctor) a.map).symm ≪≫
      eqToIso (congrArg (fun m => relativeCechReindex.{u + 1, u, u, u + 1}
        (C := Scheme.{u}) m (𝟙 X.toSchPseudofunctor) a.map) hEq1) ≪≫
      relativeCechReindexId J (𝟙 X.toSchPseudofunctor) a.map
    have hEquiv : ∀ W, (F.app W).toFunctor.IsEquivalence := fun W =>
      (CategoryTheory.Equivalence.mk (F.app W).toFunctor (G.app W).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp unit W))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp counit W))).isEquivalence_functor
    have hEt := equivalenceHom_reprEtale F.equivalenceOfIsEquivalence (hGroupoid I) (hGroupoid J)
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at hEt
    exact hEtaleToSmooth hEt
  | succ k ih =>
    intro I J _ _ r hr_inj hcard
    have hne : (Finset.univ.filter fun i : I => ¬ ∃ j : J, r j = i).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    have hi₀_not : ¬ ∃ j : J, r j = i₀ := (Finset.mem_filter.mp hi₀).2
    let I' := {i : I // i ≠ i₀}
    let r' : J → I' := fun j => ⟨r j, fun h => hi₀_not ⟨j, h⟩⟩
    have hr'_inj : Function.Injective r' := fun j₁ j₂ h =>
      hr_inj (congrArg Subtype.val h)
    have hcard' : (Finset.univ.filter fun i : I' => ¬ ∃ j : J, r' j = i).card = k := by
      let S := Finset.univ.filter fun i : I => ¬ ∃ j : J, r j = i
      let S' := Finset.univ.filter fun i : I' => ¬ ∃ j : J, r' j = i
      have hbi : S'.card = (S.erase i₀).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          refine Finset.mem_erase.mpr ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rintro ⟨j, hj⟩
          exact hx' ⟨j, Subtype.ext hj⟩
        · intro x₁ _ x₂ _ h
          exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hne₀, hyS⟩
          have hy' := (Finset.mem_filter.mp hyS).2
          refine ⟨⟨y, hne₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rintro ⟨j, hj⟩
          exact hy' ⟨j, congrArg Subtype.val hj⟩
      rw [hbi, Finset.card_erase_of_mem hi₀, hcard]
      omega
    have hIH := ih r' hr'_inj (by convert hcard')
    have hDropSmooth := relativeCechReindex_subtype_smooth a i₀
    have hcomp : r = (Subtype.val : I' → I) ∘ r' := rfl
    let f1 : relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I (𝟙 X.toSchPseudofunctor) a.map ⟶
        relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I' (𝟙 X.toSchPseudofunctor) a.map :=
      relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) (Subtype.val : I' → I) (𝟙 X.toSchPseudofunctor) a.map
    let f2 : relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I' (𝟙 X.toSchPseudofunctor) a.map ⟶
        relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) J (𝟙 X.toSchPseudofunctor) a.map :=
      relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u}) r' (𝟙 X.toSchPseudofunctor) a.map
    let fComp : relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) I (𝟙 X.toSchPseudofunctor) a.map ⟶
        relativeCechLevel.{u + 1, u, u, u + 1} (C := Scheme.{u}) J (𝟙 X.toSchPseudofunctor) a.map :=
      f1 ≫ f2
    have hCompSmooth : IsRepresentableWith (HoldsViaSome @Smooth) fComp :=
      compositionRepresentableSmooth f1 f2 hDropSmooth hIH
    let hIso : fComp ≅ relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
        r (𝟙 X.toSchPseudofunctor) a.map :=
      (relativeCechReindexComp (Subtype.val : I' → I) r' (𝟙 X.toSchPseudofunctor) a.map).symm ≪≫
        eqToIso (congrArg (fun m => relativeCechReindex.{u + 1, u, u, u + 1}
          (C := Scheme.{u}) m (𝟙 X.toSchPseudofunctor) a.map) hcomp.symm)
    exact isRepresentableWith_of_iso hIso hCompSmooth


end HodgeAtoms.Stack
