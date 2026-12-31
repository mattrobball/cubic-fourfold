module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map map_comp_eq map_id_eq forget map_map_base)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A lift into the section stack of a sheaf is a fibrewise equivalence when the source,
with the lifted section, is equivalent to the category of elements of the sheaf. -/
theorem cartesianBundleSectionStack_lift_isFiberwiseEquiv {Y X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (p : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (s : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map p).obj y)))
    (hs : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      s y' = (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map ((map p).map f).op (s y))
    (e : Y.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).Elements)
    [e.IsEquivalence]
    (heobj : ∀ y, e.obj y =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).elementsMk ((map p).op.obj y) (s y.unop))
    (heπ : e ⋙ Functor.Elements.π (M.obj ⋙ CategoryTheory.forget AddCommGrpCat) =
      (map p).op) :
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := Y) (Y := (cartesianBundleSectionStack X M).1)
      (cartesianBundleSectionStack_lift M p s hs) := by
  obtain ⟨univ, hcompare, -, -, huniv⟩ := cartesianBundleSectionStack_represents_explicit X M
  let proj : (cartesianBundleSectionStack X M).1.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (cartesianBundleSectionStack X M).2.1
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let L : Y.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor :=
    cartesianBundleSectionStack_lift M p s hs
  let CV : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
      F.Elements :=
    { obj := fun y => ⟨univ.1 y⟩
      map := fun f => ⟨(map proj).op.map f, univ.2 f⟩
      map_id := fun y => Functor.Elements.Hom.ext ((map proj).op.map_id y)
      map_comp := fun f g => Functor.Elements.Hom.ext ((map proj).op.map_comp f g) }
  have : CV.IsEquivalence := hcompare
  have hLp : map L ⋙ map proj = map p := by
    rw [← map_comp_eq]
    exact congrArg map (cartesianBundleSectionStack_lift_proj M p s hs)
  have hobj : ∀ y, (map proj).obj ((map L).obj y) = (map p).obj y :=
    fun y => Functor.congr_obj hLp y
  have hF : ∀ {a b c : X.toSchPseudofunctor.CoGrothendieck} (h1 : a = b) (h2 : b = c)
      (x : F.obj (op c)),
      F.map (eqToHom h1).op (F.map (eqToHom h2).op x) = F.map (eqToHom (h1.trans h2)).op x := by
    intro a b c h1 h2 x
    subst h1 h2
    simp
  have hval : ∀ y, univ.1 (op ((map L).obj y)) = F.map (eqToHom (hobj y)).op (s y) := by
    intro y
    refine (huniv L y).trans ?_
    rw [cartesianBundleSectionStack_lift_sec]
    exact hF _ _ _
  let β : e ≅ (map L).op ⋙ CV :=
    NatIso.ofComponents (fun y => eqToIso (heobj y) ≪≫
      Functor.Elements.isoMk (eqToIso (congrArg op (hobj y.unop).symm)) (by
        change F.map (eqToHom (congrArg op (hobj y.unop).symm)) (s y.unop) =
          univ.1 (op ((map L).obj y.unop))
        rw [hval, eqToHom_op])) (by
      intro a b g
      apply Functor.Elements.hom_ext
      change (e.map g).hom ≫ ((eqToHom (heobj b)).hom ≫
          eqToHom (congrArg op (hobj b.unop).symm)) =
        ((eqToHom (heobj a)).hom ≫ eqToHom (congrArg op (hobj a.unop).symm)) ≫
          (map proj).op.map ((map L).op.map g)
      have h1 := Functor.congr_hom heπ g
      have h2 := Functor.congr_hom (congrArg Functor.op hLp) g
      dsimp only [Functor.comp_map, Functor.Elements.π_map, Functor.op_map] at h1 h2 ⊢
      erw [h1, h2]
      simp only [Functor.Elements.eqToHom_hom, Category.assoc, eqToHom_trans,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id])
  have : ((map L).op ⋙ CV).IsEquivalence := Functor.isEquivalence_of_iso β
  have : (map L).op.IsEquivalence := Functor.isEquivalence_of_comp_right (map L).op CV
  have : (map L).IsEquivalence := (map L).op.asEquivalence.unop.isEquivalence_functor
  exact isFiberwiseEquiv_of_map_isEquivalence (V := Y)
    (L := (cartesianBundleSectionStack X M).1) L this

/-- A morphism into the section stack which is a section of the projection up to isomorphism
is moved to the zero section by an automorphism of the section stack over the base. -/
theorem exists_cartesianBundleSectionStack_translation_to_zero {X : StackInGroupoids.{u}}
    (M : Sheaf ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (t : X.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor)
    (θ : t ≫ (show (cartesianBundleSectionStack X M).1.toSchPseudofunctor ⟶
      X.toSchPseudofunctor from (cartesianBundleSectionStack X M).2.1) ≅
        𝟙 X.toSchPseudofunctor) :
    ∃ T : (cartesianBundleSectionStack X M).1.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack X M).1.toSchPseudofunctor,
      T ≫ (show (cartesianBundleSectionStack X M).1.toSchPseudofunctor ⟶
          X.toSchPseudofunctor from (cartesianBundleSectionStack X M).2.1) =
        (cartesianBundleSectionStack X M).2.1 ∧
      StackInGroupoids.Hom.IsFiberwiseEquiv (X := (cartesianBundleSectionStack X M).1)
        (Y := (cartesianBundleSectionStack X M).1) T ∧
      Nonempty (t ≫ T ≅ (cartesianBundleSectionStack X M).2.2) := by
  obtain ⟨univ, hcompare, hzp, hz0, huniv⟩ := cartesianBundleSectionStack_represents_explicit X M
  let proj : (cartesianBundleSectionStack X M).1.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (cartesianBundleSectionStack X M).2.1
  let zero : X.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor :=
    (cartesianBundleSectionStack X M).2.2
  let F := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let CV : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
      F.Elements :=
    { obj := fun y => ⟨univ.1 y⟩
      map := fun f => ⟨(map proj).op.map f, univ.2 f⟩
      map_id := fun y => Functor.Elements.Hom.ext ((map proj).op.map_id y)
      map_comp := fun f g => Functor.Elements.Hom.ext ((map proj).op.map_comp f g) }
  have : CV.IsEquivalence := hcompare
  let η : map t ⋙ map proj ≅ 𝟭 _ :=
    eqToIso (map_comp_eq t proj).symm ≪≫
      NatIso.ofComponents (fun x => totalModificationComponent θ x)
        (fun f => totalModificationComponent_naturality θ f) ≪≫ eqToIso (map_id_eq _)
  let u₀ : ∀ v : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieck,
      M.obj.obj (op ((map proj).obj v)) := fun v => univ.1 (op v)
  let σ : ∀ x : X.toSchPseudofunctor.CoGrothendieck, M.obj.obj (op x) :=
    fun x => M.obj.map (η.inv.app x).op (u₀ ((map t).obj x))
  have hu : ∀ {v' v} (g : v' ⟶ v), u₀ v' = M.obj.map ((map proj).map g).op (u₀ v) :=
    fun g => (univ.2 g.op).symm
  have hσ : ∀ {x' x : X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x),
      σ x' = M.obj.map f.op (σ x) := by
    intro x' x f
    change M.obj.map (η.inv.app x').op (u₀ ((map t).obj x')) =
      M.obj.map f.op (M.obj.map (η.inv.app x).op (u₀ ((map t).obj x)))
    rw [hu ((map t).map f), ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← M.obj.map_comp, ← M.obj.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun g => M.obj.map g.op (u₀ ((map t).obj x))) (η.inv.naturality f).symm
  let s : ∀ v : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieck,
      F.obj (op ((map proj).obj v)) := fun v => u₀ v - σ ((map proj).obj v)
  have hs : ∀ {v' v : (cartesianBundleSectionStack X M).1.toSchPseudofunctor.CoGrothendieck}
      (g : v' ⟶ v), s v' = F.map ((map proj).map g).op (s v) := by
    intro v' v g
    change u₀ v' - σ ((map proj).obj v') =
      M.obj.map ((map proj).map g).op (u₀ v - σ ((map proj).obj v))
    rw [map_sub, ← hu g, ← hσ ((map proj).map g)]
  have hσop : ∀ {a b : X.toSchPseudofunctor.CoGrothendieckᵒᵖ} (g : a ⟶ b),
      M.obj.map g (σ a.unop) = σ b.unop := fun g => (hσ g.unop).symm
  let Tr : F.Elements ⥤ F.Elements :=
    { obj := fun a => F.elementsMk a.obj
        ((show M.obj.obj a.obj from a.val) - σ a.obj.unop)
      map := fun {a b} g => Functor.Elements.homMk g.hom (by
        change M.obj.map g.hom ((show M.obj.obj a.obj from a.val) - σ a.obj.unop) =
          (show M.obj.obj b.obj from b.val) - σ b.obj.unop
        rw [map_sub, hσop g.hom]
        exact congrArg (· - σ b.obj.unop) g.map_val) }
  let Tr' : F.Elements ⥤ F.Elements :=
    { obj := fun a => F.elementsMk a.obj
        ((show M.obj.obj a.obj from a.val) + σ a.obj.unop)
      map := fun {a b} g => Functor.Elements.homMk g.hom (by
        change M.obj.map g.hom ((show M.obj.obj a.obj from a.val) + σ a.obj.unop) =
          (show M.obj.obj b.obj from b.val) + σ b.obj.unop
        rw [map_add, hσop g.hom]
        exact congrArg (· + σ b.obj.unop) g.map_val) }
  let E : F.Elements ≌ F.Elements :=
    CategoryTheory.Equivalence.mk Tr Tr'
      (NatIso.ofComponents (fun a => Functor.Elements.isoMk (Iso.refl a.obj) (by
        change F.map (𝟙 a.obj) a.val =
          ((show M.obj.obj a.obj from a.val) - σ a.obj.unop) + σ a.obj.unop
        rw [F.map_id, sub_add_cancel]
        rfl)) (fun g => Functor.Elements.hom_ext (by
          change g.hom ≫ 𝟙 _ = 𝟙 _ ≫ g.hom
          rw [Category.comp_id, Category.id_comp])))
      (NatIso.ofComponents (fun a => Functor.Elements.isoMk (Iso.refl a.obj) (by
        change F.map (𝟙 a.obj)
            (((show M.obj.obj a.obj from a.val) + σ a.obj.unop) - σ a.obj.unop) = a.val
        rw [F.map_id, add_sub_cancel_right]
        rfl)) (fun g => Functor.Elements.hom_ext (by
          change g.hom ≫ 𝟙 _ = 𝟙 _ ≫ g.hom
          rw [Category.comp_id, Category.id_comp])))
  have : Tr.IsEquivalence := E.isEquivalence_functor
  let T : (cartesianBundleSectionStack X M).1.toSchPseudofunctor ⟶
      (cartesianBundleSectionStack X M).1.toSchPseudofunctor :=
    cartesianBundleSectionStack_lift M proj s hs
  have hTp : T ≫ proj = proj := cartesianBundleSectionStack_lift_proj M proj s hs
  have hT : StackInGroupoids.Hom.IsFiberwiseEquiv (X := (cartesianBundleSectionStack X M).1)
      (Y := (cartesianBundleSectionStack X M).1) T :=
    cartesianBundleSectionStack_lift_isFiberwiseEquiv M proj s hs (CV ⋙ Tr)
      (fun _ => rfl) rfl
  refine ⟨T, hTp, hT, ?_⟩
  let a : X.toSchPseudofunctor ⟶ (cartesianBundleSectionStack X M).1.toSchPseudofunctor :=
    t ≫ T
  have hTπ : map T ⋙ map proj = map proj := by
    rw [← map_comp_eq]
    exact congrArg map hTp
  have hκ1 : map a ⋙ map proj = map t ⋙ map proj := by
    rw [show map a = map t ⋙ map T from map_comp_eq t T]
    exact congrArg (fun G => map t ⋙ G) hTπ
  have hκ2 : map zero ⋙ map proj = 𝟭 _ := by
    rw [← map_comp_eq]
    exact (congrArg map (show zero ≫ proj = 𝟙 X.toSchPseudofunctor from hzp)).trans
      (map_id_eq _)
  let κ : map a ⋙ map proj ≅ map zero ⋙ map proj :=
    eqToIso hκ1 ≪≫ η ≪≫ eqToIso hκ2.symm
  have hs0 : ∀ x, s ((map t).obj x) = (0 : M.obj.obj (op ((map proj).obj ((map t).obj x)))) := by
    intro x
    change u₀ ((map t).obj x) - σ ((map proj).obj ((map t).obj x)) = 0
    rw [sub_eq_zero, hσ (show (map proj).obj ((map t).obj x) ⟶ x from η.hom.app x)]
    change _ = M.obj.map (η.hom.app x).op
      (M.obj.map (η.inv.app x).op (u₀ ((map t).obj x)))
    rw [← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← op_comp, η.hom_inv_id_app, op_id,
      M.obj.map_id]
    rfl
  have hzero : ∀ x, univ.1 (op ((map a).obj x)) =
      (0 : M.obj.obj (op ((map proj).obj ((map a).obj x)))) := by
    intro x
    refine (huniv T ((map t).obj x)).trans ?_
    rw [cartesianBundleSectionStack_lift_sec, hs0]
    have hF0 : ∀ {a b : X.toSchPseudofunctor.CoGrothendieckᵒᵖ} (f : a ⟶ b),
        F.map f (0 : M.obj.obj a) = (0 : M.obj.obj b) := fun f => map_zero (M.obj.map f).hom
    exact (congrArg _ (hF0 _)).trans (hF0 _)
  let β : (map a).op ⋙ CV ≅ (map zero).op ⋙ CV :=
    NatIso.ofComponents (fun x => Functor.Elements.isoMk (κ.app x.unop).symm.op (by
      change M.obj.map (κ.inv.app x.unop).op (univ.1 (op ((map a).obj x.unop))) =
        univ.1 (op ((map zero).obj x.unop))
      rw [hzero, hz0]
      exact map_zero _)) (by
      intro b c g
      apply Functor.Elements.hom_ext
      exact congrArg Quiver.Hom.op (κ.inv.naturality g.unop).symm)
  let β' : (map a).op ≅ (map zero).op := Functor.fullyFaithfulCancelRight CV β
  let ρ : map zero ≅ map a := NatIso.removeOp β'
  have hid3 : ∀ {A B : Scheme.{u}} (h : A = B) (h' : B = A),
      eqToHom h ≫ 𝟙 B ≫ eqToHom h' = 𝟙 A := by
    intro A B h h'
    subst h
    simp
  have hηb : ∀ x, (forget X.toSchPseudofunctor).map (η.hom.app x) = 𝟙 x.base := by
    intro x
    have hm : (forget X.toSchPseudofunctor).map (totalModificationComponent θ x).hom =
        𝟙 x.base := rfl
    simp only [η, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
      NatIso.ofComponents_hom_app, Functor.map_comp, eqToHom_map]
    erw [hm]
    exact hid3 _ _
  have hbase : ∀ x, (ρ.symm.hom.app x).base = 𝟙 x.base := by
    intro x
    have h : (map proj).map (ρ.inv.app x) = κ.hom.app x := by
      have h' : CV.map (β'.inv.app (op x)) = β.inv.app (op x) := by
        simp [β']
      exact congrArg (fun m => m.hom.unop) h'
    have hk : (forget X.toSchPseudofunctor).map (κ.hom.app x) = 𝟙 x.base := by
      simp only [κ, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
        Functor.map_comp, eqToHom_map]
      erw [hηb]
      exact hid3 _ _
    exact (map_map_base proj (ρ.inv.app x)).symm.trans
      ((congrArg (fun m => (forget X.toSchPseudofunctor).map m) h).trans hk)
  obtain ⟨i, -⟩ := exists_strongTransIso_of_total a zero ρ.symm hbase
  exact ⟨i⟩

/-- A 2-Cartesian pullback of a stack equivalent to the category of elements of a sheaf is
equivalent, over the base, to the section stack of the pulled back sheaf. -/
theorem exists_fiberwiseEquiv_sectionStack_of_isTwoCartesian
    {A M Q B : StackInGroupoids.{u}} {top : StackInGroupoids.Hom A Q}
    {p : StackInGroupoids.Hom A M} {π : StackInGroupoids.Hom Q B}
    {q : StackInGroupoids.Hom M B} (hsq : IsTwoCartesian top p π q)
    (N : Sheaf ((Pseudofunctor.CoGrothendieck.forget B.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (N' : Sheaf ((Pseudofunctor.CoGrothendieck.forget M.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) AddCommGrpCat.{u})
    (α : (N'.obj ⋙ CategoryTheory.forget AddCommGrpCat) ≅
      (map q).op ⋙ (N.obj ⋙ CategoryTheory.forget AddCommGrpCat))
    (e : Q.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤
      (N.obj ⋙ CategoryTheory.forget AddCommGrpCat).Elements)
    [e.IsEquivalence]
    (he : e ⋙ Functor.Elements.π (N.obj ⋙ CategoryTheory.forget AddCommGrpCat) = (map π).op) :
    ∃ φ : A.toSchPseudofunctor ⟶ (cartesianBundleSectionStack M N').1.toSchPseudofunctor,
      StackInGroupoids.Hom.IsFiberwiseEquiv (X := A) (Y := (cartesianBundleSectionStack M N').1)
        φ ∧
      Nonempty (φ ≫ (show (cartesianBundleSectionStack M N').1.toSchPseudofunctor ⟶
          M.toSchPseudofunctor from (cartesianBundleSectionStack M N').2.1) ≅
        (show A.toSchPseudofunctor ⟶ M.toSchPseudofunctor from p)) := by
  let F := N.obj ⋙ CategoryTheory.forget AddCommGrpCat
  have hobj : ∀ y, (e.obj y).obj = (map π).op.obj y := fun y => Functor.congr_obj he y
  let s : ∀ y : Q.toSchPseudofunctor.CoGrothendieck, F.obj (op ((map π).obj y)) :=
    fun y => F.map (eqToHom (hobj (op y))) (e.obj (op y)).val
  have hs : ∀ {y' y : Q.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      s y' = F.map ((map π).map f).op (s y) := by
    intro y' y f
    have h1 : (e.map f.op).hom = eqToHom (hobj (op y)) ≫ ((map π).map f).op ≫
        eqToHom (hobj (op y')).symm := Functor.congr_hom he f.op
    have h2 : (e.map f.op).hom ≫ eqToHom (hobj (op y')) =
        eqToHom (hobj (op y)) ≫ ((map π).map f).op := by
      rw [h1]
      simp
    change F.map (eqToHom (hobj (op y'))) (e.obj (op y')).val =
      F.map ((map π).map f).op (F.map (eqToHom (hobj (op y))) (e.obj (op y)).val)
    rw [← (e.map f.op).map_val, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← F.map_comp, ← F.map_comp, h2]
  have heobj : ∀ y, e.obj y = F.elementsMk ((map π).op.obj y) (s y.unop) :=
    fun y => Functor.Elements.ext _ _ (hobj y) rfl
  have hℓ := cartesianBundleSectionStack_lift_isFiberwiseEquiv N π s hs e heobj he
  let ℓ : Q.toSchPseudofunctor ⟶ (cartesianBundleSectionStack B N).1.toSchPseudofunctor :=
    cartesianBundleSectionStack_lift N π s hs
  let projN : (cartesianBundleSectionStack B N).1.toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    (cartesianBundleSectionStack B N).2.1
  have hℓp : ℓ ≫ projN = π := cartesianBundleSectionStack_lift_proj N π s hs
  let q' : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    (show M.toSchPseudofunctor ⟶ B.toSchPseudofunctor from q) ≫ 𝟙 B.toSchPseudofunctor
  have hq' : map q' = map (show M.toSchPseudofunctor ⟶ B.toSchPseudofunctor from q) := by
    rw [show map q' = map (show M.toSchPseudofunctor ⟶ B.toSchPseudofunctor from q) ⋙
      map (𝟙 B.toSchPseudofunctor) from map_comp_eq _ _, map_id_eq]
    rfl
  obtain ⟨L, -, sq, -⟩ := cartesianBundleSectionStack_baseChangeSquareAt (Y := M) (X := B) q'
    N' N (α ≪≫ eqToIso (by rw [hq']))
  have hV : IsTwoCartesian (A := (cartesianBundleSectionStack M N').1)
      (B := (cartesianBundleSectionStack B N).1) (C := M) (D := B)
      L (cartesianBundleSectionStack M N').2.1 projN q' :=
    ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
  have hid : StackInGroupoids.Hom.IsFiberwiseEquiv (X := B) (Y := B)
      (𝟙 B.toSchPseudofunctor) := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    change (𝟭 _).IsEquivalence
    infer_instance
  let πS : Q.toSchPseudofunctor ⟶ B.toSchPseudofunctor := π
  let i : ℓ ≫ projN ≅ πS ≫ 𝟙 B.toSchPseudofunctor :=
    eqToIso (show ℓ ≫ projN = πS from hℓp) ≪≫ (Bicategory.rightUnitor πS).symm
  have c1 : IsTwoCartesian (A := Q) (B := (cartesianBundleSectionStack B N).1) (C := B) (D := B)
      ℓ π projN (𝟙 B.toSchPseudofunctor) :=
    isTwoCartesian_of_isFiberwiseEquiv hℓ hid i.hom.as
      (fun U => ⟨i.inv.as.app U, congrArg (fun m => m.as.app U) i.hom_inv_id,
        congrArg (fun m => m.as.app U) i.inv_hom_id⟩)
  have c2 := isTwoCartesian_paste_left (top' := (show A.toSchPseudofunctor ⟶ Q.toSchPseudofunctor from top) ≫ ℓ)
    (bottom' := q') c1 hsq rfl rfl
  obtain ⟨φ, hφ, ⟨j, hj⟩, -⟩ := exists_apex_equivalence_both_edges c2 hV
  refine ⟨φ, ?_, ⟨Pseudofunctor.StrongTrans.isoMk (fun a => @asIso _ _ _ _ (j.app a) (hj a))
    (fun g => j.naturality g)⟩⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  exact fun T => hφ (op T)

end HodgeAtoms.Stack
