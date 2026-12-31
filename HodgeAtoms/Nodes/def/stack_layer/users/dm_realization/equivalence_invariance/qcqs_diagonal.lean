module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# An equivalence over a base carries the property: quasi-compact and quasi-separated diagonal
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For stacks in groupoids `𝒳`, `𝒴` on schemes and a morphism `e : 𝒳 ⟶ 𝒴` whose component over
every scheme is an equivalence of fibre groupoids: if `𝒳` has quasi-compact and quasi-separated diagonal, so does `𝒴`. -/
@[blueprint "def.stack_layer.users.dm_realization.equivalence_invariance.qcqs_diagonal"]
theorem equivalence_invariance_qcqs_diagonal {𝒳 𝒴 : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom 𝒳 𝒴) (he : e.IsFiberwiseEquiv)
    (h : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳) :
    dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒴 := by
  have he' : ∀ c : LocallyDiscrete Scheme.{u}ᵒᵖ, (e.app c).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he T
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (η := (e : 𝒳.toSchPseudofunctor ⟶ 𝒴.toSchPseudofunctor))
  let e' : 𝒴.toSchPseudofunctor ⟶ 𝒳.toSchPseudofunctor := E.inv
  intro T a b
  let a' : (schemeStack T).toSchPseudofunctor ⟶ 𝒳.toSchPseudofunctor :=
    (a : (schemeStack T).toSchPseudofunctor ⟶ 𝒴.toSchPseudofunctor) ≫ e'
  let b' : (schemeStack T).toSchPseudofunctor ⟶ 𝒳.toSchPseudofunctor :=
    (b : (schemeStack T).toSchPseudofunctor ⟶ 𝒴.toSchPseudofunctor) ≫ e'
  obtain ⟨R, hqc, hqs⟩ := h T a' b'
  let counit (c : Scheme.{u}ᵒᵖ) (z : 𝒴.toSchPseudofunctor.obj ⟨c⟩) :
      (e.app ⟨c⟩).toFunctor.obj ((e.app ⟨c⟩).toFunctor.inv.obj z) ≅ z :=
    (e.app ⟨c⟩).toFunctor.asEquivalence.counitIso.app z
  have counit_nat (c : Scheme.{u}ᵒᵖ) {z₁ z₂ : 𝒴.toSchPseudofunctor.obj ⟨c⟩} (f : z₁ ⟶ z₂) :
      (e.app ⟨c⟩).toFunctor.map ((e.app ⟨c⟩).toFunctor.inv.map f) ≫ (counit c z₂).hom =
        (counit c z₁).hom ≫ f :=
    (e.app ⟨c⟩).toFunctor.asEquivalence.counitIso.hom.naturality f
  have counit_inv_nat (c : Scheme.{u}ᵒᵖ) {z₁ z₂ : 𝒴.toSchPseudofunctor.obj ⟨c⟩} (f : z₁ ⟶ z₂) :
      f ≫ (counit c z₂).inv =
        (counit c z₁).inv ≫ (e.app ⟨c⟩).toFunctor.map ((e.app ⟨c⟩).toFunctor.inv.map f) :=
    (e.app ⟨c⟩).toFunctor.asEquivalence.counitIso.inv.naturality f
  let castIso {c : Scheme.{u}ᵒᵖ} {x y : (schemeStack T).toSchPseudofunctor.obj ⟨c⟩}
      (i : (a'.app ⟨c⟩).toFunctor.obj x ≅ (b'.app ⟨c⟩).toFunctor.obj y) :
      (e.app ⟨c⟩).toFunctor.inv.obj ((a.app ⟨c⟩).toFunctor.obj x) ≅
        (e.app ⟨c⟩).toFunctor.inv.obj ((b.app ⟨c⟩).toFunctor.obj y) := i
  let Φ (c : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a'.app ⟨c⟩).toFunctor (b'.app ⟨c⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor :=
    { obj := fun p =>
        ⟨p.fst, p.snd,
          (counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).symm ≪≫
            (e.app ⟨c⟩).toFunctor.mapIso (castIso p.iso) ≪≫
            counit c ((b.app ⟨c⟩).toFunctor.obj p.snd)⟩
      map := fun {p q} k =>
        ⟨k.fst, k.snd, by
          dsimp
          have hkw : (e.app ⟨c⟩).toFunctor.inv.map ((a.app ⟨c⟩).toFunctor.map k.fst) ≫
              (castIso q.iso).hom =
              (castIso p.iso).hom ≫
                (e.app ⟨c⟩).toFunctor.inv.map ((b.app ⟨c⟩).toFunctor.map k.snd) := k.w
          calc
            (a.app ⟨c⟩).toFunctor.map k.fst ≫
                (counit c ((a.app ⟨c⟩).toFunctor.obj q.fst)).inv ≫
                (e.app ⟨c⟩).toFunctor.map (castIso q.iso).hom ≫
                (counit c ((b.app ⟨c⟩).toFunctor.obj q.snd)).hom
              = ((a.app ⟨c⟩).toFunctor.map k.fst ≫
                  (counit c ((a.app ⟨c⟩).toFunctor.obj q.fst)).inv) ≫
                  (e.app ⟨c⟩).toFunctor.map (castIso q.iso).hom ≫
                  (counit c ((b.app ⟨c⟩).toFunctor.obj q.snd)).hom := by
                simp only [Category.assoc]
            _ = (counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                  ((e.app ⟨c⟩).toFunctor.map
                      ((e.app ⟨c⟩).toFunctor.inv.map ((a.app ⟨c⟩).toFunctor.map k.fst)) ≫
                    (e.app ⟨c⟩).toFunctor.map (castIso q.iso).hom) ≫
                  (counit c ((b.app ⟨c⟩).toFunctor.obj q.snd)).hom := by
                rw [counit_inv_nat]; simp only [Category.assoc]
            _ = (counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                  (e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom ≫
                  ((e.app ⟨c⟩).toFunctor.map
                      ((e.app ⟨c⟩).toFunctor.inv.map ((b.app ⟨c⟩).toFunctor.map k.snd)) ≫
                    (counit c ((b.app ⟨c⟩).toFunctor.obj q.snd)).hom) := by
                rw [← Functor.map_comp, hkw, Functor.map_comp]
                simp only [Category.assoc]
            _ = ((counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                  (e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom ≫
                  (counit c ((b.app ⟨c⟩).toFunctor.obj p.snd)).hom) ≫
                  (b.app ⟨c⟩).toFunctor.map k.snd := by
                rw [counit_nat]; simp only [Category.assoc]⟩ }
  let Ψ (c : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor ⥤
        CategoricalPullback (a'.app ⟨c⟩).toFunctor (b'.app ⟨c⟩).toFunctor :=
    { obj := fun q =>
        ⟨q.fst, q.snd, (e.app ⟨c⟩).toFunctor.inv.mapIso q.iso⟩
      map := fun {p q} k =>
        ⟨k.fst, k.snd, by
          dsimp
          change (e.app ⟨c⟩).toFunctor.inv.map ((a.app ⟨c⟩).toFunctor.map k.fst) ≫
              (e.app ⟨c⟩).toFunctor.inv.map q.iso.hom =
            (e.app ⟨c⟩).toFunctor.inv.map p.iso.hom ≫
              (e.app ⟨c⟩).toFunctor.inv.map ((b.app ⟨c⟩).toFunctor.map k.snd)
          rw [← Functor.map_comp, ← Functor.map_comp, k.w]⟩ }
  have hΦeq : ∀ c : Scheme.{u}ᵒᵖ, (Φ c).IsEquivalence := by
    intro c
    let eqv := CategoryTheory.Equivalence.mk (Φ c) (Ψ c)
      (NatIso.ofComponents (fun p => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp [Φ, Ψ]
        change (e.app ⟨c⟩).toFunctor.inv.map ((a.app ⟨c⟩).toFunctor.map (𝟙 p.fst)) ≫
            (e.app ⟨c⟩).toFunctor.inv.map
              ((counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                (e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom ≫
                (counit c ((b.app ⟨c⟩).toFunctor.obj p.snd)).hom) =
          (castIso p.iso).hom ≫ (e.app ⟨c⟩).toFunctor.inv.map ((b.app ⟨c⟩).toFunctor.map (𝟙 p.snd))
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        apply (e.app ⟨c⟩).toFunctor.map_injective
        rw [← cancel_mono (counit c ((b.app ⟨c⟩).toFunctor.obj p.snd)).hom]
        rw [counit_nat]
        simp only [Iso.hom_inv_id_assoc]))
        (fun _ => CategoricalPullback.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
      (NatIso.ofComponents (fun q => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp [Φ, Ψ]
        change (a.app ⟨c⟩).toFunctor.map (𝟙 q.fst) ≫ q.iso.hom =
          ((counit c ((a.app ⟨c⟩).toFunctor.obj q.fst)).inv ≫
            (e.app ⟨c⟩).toFunctor.map ((e.app ⟨c⟩).toFunctor.inv.map q.iso.hom) ≫
            (counit c ((b.app ⟨c⟩).toFunctor.obj q.snd)).hom) ≫
          (b.app ⟨c⟩).toFunctor.map (𝟙 q.snd)
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        rw [counit_nat, Iso.inv_hom_id_assoc]))
        (fun _ => CategoricalPullback.hom_ext
          ((Category.comp_id _).trans (Category.id_comp _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
    exact eqv.isEquivalence_functor
  have hiso : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {c₁ c₂ : Scheme.{u}ᵒᵖ} (u : c₁ ⟶ c₂)
      (x : CategoricalPullback (f.app ⟨c₁⟩).toFunctor (g.app ⟨c₁⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫ (G.map u.toLoc).toFunctor.map x.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app x.snd := by
    intro F G H f g c₁ c₂ u x
    rfl
  have hΦnat : ∀ {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u ⋙ Φ c' ≅ Φ c ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u := by
    intro c c' u
    let e'nat (z : 𝒴.toSchPseudofunctor.obj ⟨c⟩) :
        (e.app ⟨c'⟩).toFunctor.inv.obj ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj z) ≅
          (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((e.app ⟨c⟩).toFunctor.inv.obj z) :=
      (Cat.Hom.toNatIso (e'.naturality u.toLoc)).app z
    let enat (w : 𝒳.toSchPseudofunctor.obj ⟨c⟩) :
        (e.app ⟨c'⟩).toFunctor.obj ((𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.obj w) ≅
          (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((e.app ⟨c⟩).toFunctor.obj w) :=
      (Cat.Hom.toNatIso (e.naturality u.toLoc)).app w
    have hcomp : ∀ z : 𝒴.toSchPseudofunctor.obj ⟨c⟩,
        (e.app ⟨c'⟩).toFunctor.map (e'nat z).hom ≫
          (enat ((e.app ⟨c⟩).toFunctor.inv.obj z)).hom ≫
          (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map (counit c z).hom =
        (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj z)).hom :=
      fun z => Pseudofunctor.StrongTrans.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp
        e u.toLoc z
    have hA : ∀ z : 𝒴.toSchPseudofunctor.obj ⟨c⟩,
        (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj z)).inv ≫
          (e.app ⟨c'⟩).toFunctor.map (e'nat z).hom =
        (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map (counit c z).inv ≫
          (enat ((e.app ⟨c⟩).toFunctor.inv.obj z)).inv := by
      intro z
      rw [← cancel_epi (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj z)).hom]
      rw [Iso.hom_inv_id_assoc, ← hcomp z]
      simp only [Category.assoc]
      rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    have hB : ∀ z : 𝒴.toSchPseudofunctor.obj ⟨c⟩,
        (enat ((e.app ⟨c⟩).toFunctor.inv.obj z)).inv ≫
          (e.app ⟨c'⟩).toFunctor.map (e'nat z).inv =
        (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map (counit c z).hom ≫
          (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj z)).inv := by
      intro z
      rw [← cancel_mono (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj z)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← hcomp z]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp, ← Category.assoc (enat _).inv, Iso.inv_hom_id, Category.id_comp]
    refine NatIso.ofComponents
      (fun p => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        let anat : (a.app ⟨c'⟩).toFunctor.obj
              (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.fst) ⟶
            (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((a.app ⟨c⟩).toFunctor.obj p.fst) :=
          (a.naturality u.toLoc).hom.toNatTrans.app p.fst
        let bnatInv : (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((b.app ⟨c⟩).toFunctor.obj p.snd) ⟶
            (b.app ⟨c'⟩).toFunctor.obj
              (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd) :=
          (b.naturality u.toLoc).inv.toNatTrans.app p.snd
        let uiso : (e.app ⟨c'⟩).toFunctor.inv.obj
              ((a.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.fst)) ≅
            (e.app ⟨c'⟩).toFunctor.inv.obj
              ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd)) :=
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u).obj p).iso
        have hLHS : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj ((Φ c).obj p)).iso.hom =
            anat ≫
              (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                  (e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom ≫
                  (counit c ((b.app ⟨c⟩).toFunctor.obj p.snd)).hom) ≫
              bnatInv :=
          hiso a b u ((Φ c).obj p)
        have hRHS : uiso.hom =
            (e.app ⟨c'⟩).toFunctor.inv.map anat ≫
              (e'nat ((a.app ⟨c⟩).toFunctor.obj p.fst)).hom ≫
              (𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map (castIso p.iso).hom ≫
              (e'nat ((b.app ⟨c⟩).toFunctor.obj p.snd)).inv ≫
              (e.app ⟨c'⟩).toFunctor.inv.map bnatInv := by
          have ha' : (a'.naturality u.toLoc).hom.toNatTrans.app p.fst =
              (e'.app ⟨c'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app p.fst) ≫
                (e'.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨c⟩).toFunctor.obj p.fst) :=
            Pseudofunctor.StrongTrans.comp_naturality_hom_app a e' u.toLoc p.fst
          have hb' : (b'.naturality u.toLoc).inv.toNatTrans.app p.snd =
              (e'.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj p.snd) ≫
                (e'.app ⟨c'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app p.snd) := by
            have hbhom := Pseudofunctor.StrongTrans.comp_naturality_hom_app b e' u.toLoc p.snd
            let Ib' := (Cat.Hom.toNatIso (b'.naturality u.toLoc)).app p.snd
            let Ie' := (Cat.Hom.toNatIso (e'.naturality u.toLoc)).app ((b.app ⟨c⟩).toFunctor.obj p.snd)
            let Ib := (e'.app ⟨c'⟩).toFunctor.mapIso ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app p.snd)
            have hmul : (Ib ≪≫ Ie').hom = Ib'.hom := hbhom.symm
            exact (congrArg Iso.inv (Iso.ext hmul)).symm
          have hr := hiso a' b' u p
          rw [ha', hb'] at hr
          exact hr.trans (Category.assoc _ _ _)
        have hnat2 : (enat ((e.app ⟨c⟩).toFunctor.inv.obj ((a.app ⟨c⟩).toFunctor.obj p.fst))).inv ≫
            (e.app ⟨c'⟩).toFunctor.map ((𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map (castIso p.iso).hom) =
            (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map ((e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom) ≫
              (enat ((e.app ⟨c⟩).toFunctor.inv.obj ((b.app ⟨c⟩).toFunctor.obj p.snd))).inv :=
          ((Cat.Hom.toNatIso (e.naturality u.toLoc)).inv.naturality (castIso p.iso).hom).symm
        change (a.app ⟨c'⟩).toFunctor.map (𝟙 _) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj ((Φ c).obj p)).iso.hom =
          ((counit c' ((a.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.fst))).inv ≫
            (e.app ⟨c'⟩).toFunctor.map uiso.hom ≫
            (counit c' ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd))).hom) ≫
          (b.app ⟨c'⟩).toFunctor.map (𝟙 _)
        simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        rw [hLHS, hRHS]
        simp only [Functor.map_comp, Category.assoc]
        have hnat3 : (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((b.app ⟨c⟩).toFunctor.obj p.snd))).inv ≫
            (e.app ⟨c'⟩).toFunctor.map ((e.app ⟨c'⟩).toFunctor.inv.map bnatInv) ≫
            (counit c' ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd))).hom =
            bnatInv := by
          rw [counit_nat, Iso.inv_hom_id_assoc]
        calc
          anat ≫
              (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
              (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom) ≫
              (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                (counit c ((b.app ⟨c⟩).toFunctor.obj p.snd)).hom ≫
              bnatInv
            = anat ≫
                (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom) ≫
                ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (counit c ((b.app ⟨c⟩).toFunctor.obj p.snd)).hom ≫
                  (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((b.app ⟨c⟩).toFunctor.obj p.snd))).inv) ≫
                (e.app ⟨c'⟩).toFunctor.map ((e.app ⟨c'⟩).toFunctor.inv.map bnatInv) ≫
                (counit c' ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd))).hom := by
              simp only [Category.assoc, hnat3]
          _ = anat ≫
                (𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  ((e.app ⟨c⟩).toFunctor.map (castIso p.iso).hom) ≫
                  (enat ((e.app ⟨c⟩).toFunctor.inv.obj ((b.app ⟨c⟩).toFunctor.obj p.snd))).inv) ≫
                (e.app ⟨c'⟩).toFunctor.map (e'nat ((b.app ⟨c⟩).toFunctor.obj p.snd)).inv ≫
                (e.app ⟨c'⟩).toFunctor.map ((e.app ⟨c'⟩).toFunctor.inv.map bnatInv) ≫
                (counit c' ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd))).hom := by
              rw [← hB]; simp only [Category.assoc]
          _ = anat ≫
                ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (counit c ((a.app ⟨c⟩).toFunctor.obj p.fst)).inv ≫
                  (enat ((e.app ⟨c⟩).toFunctor.inv.obj ((a.app ⟨c⟩).toFunctor.obj p.fst))).inv) ≫
                (e.app ⟨c'⟩).toFunctor.map ((𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map (castIso p.iso).hom) ≫
                (e.app ⟨c'⟩).toFunctor.map (e'nat ((b.app ⟨c⟩).toFunctor.obj p.snd)).inv ≫
                (e.app ⟨c'⟩).toFunctor.map ((e.app ⟨c'⟩).toFunctor.inv.map bnatInv) ≫
                (counit c' ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd))).hom := by
              rw [← hnat2]; simp only [Category.assoc]
          _ = (anat ≫
                (counit c' ((𝒴.toSchPseudofunctor.map u.toLoc).toFunctor.obj ((a.app ⟨c⟩).toFunctor.obj p.fst))).inv) ≫
                (e.app ⟨c'⟩).toFunctor.map (e'nat ((a.app ⟨c⟩).toFunctor.obj p.fst)).hom ≫
                (e.app ⟨c'⟩).toFunctor.map ((𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map (castIso p.iso).hom) ≫
                (e.app ⟨c'⟩).toFunctor.map (e'nat ((b.app ⟨c⟩).toFunctor.obj p.snd)).inv ≫
                (e.app ⟨c'⟩).toFunctor.map ((e.app ⟨c'⟩).toFunctor.inv.map bnatInv) ≫
                (counit c' ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd))).hom := by
              rw [← hA]; simp only [Category.assoc]
          _ = (counit c' ((a.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.fst))).inv ≫
                (e.app ⟨c'⟩).toFunctor.map ((e.app ⟨c'⟩).toFunctor.inv.map anat) ≫
                (e.app ⟨c'⟩).toFunctor.map (e'nat ((a.app ⟨c⟩).toFunctor.obj p.fst)).hom ≫
                (e.app ⟨c'⟩).toFunctor.map ((𝒳.toSchPseudofunctor.map u.toLoc).toFunctor.map (castIso p.iso).hom) ≫
                (e.app ⟨c'⟩).toFunctor.map (e'nat ((b.app ⟨c⟩).toFunctor.obj p.snd)).inv ≫
                (e.app ⟨c'⟩).toFunctor.map ((e.app ⟨c'⟩).toFunctor.inv.map bnatInv) ≫
                (counit c' ((b.app ⟨c'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj p.snd))).hom := by
              rw [counit_inv_nat]; simp only [Category.assoc]))
      (fun _ => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  let R' : SpaceRep a b :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun c => R.equiv c ⋙ Φ c
      isEquivalence := fun c => by
        have := R.isEquivalence c
        have := hΦeq c
        infer_instance
      naturality := fun {c c'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (Φ c') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv c) (hΦnat u) ≪≫
          (Functor.associator _ _ _).symm }
  refine ⟨R', ?_, ?_⟩
  · exact hqc
  · exact hqs

end HodgeAtoms.Stack
