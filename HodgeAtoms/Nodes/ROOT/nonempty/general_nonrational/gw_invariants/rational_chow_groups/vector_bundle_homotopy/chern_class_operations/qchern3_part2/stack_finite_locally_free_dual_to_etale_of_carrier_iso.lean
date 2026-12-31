module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transport of a carrier isomorphism to test-point pullbacks, compatible with
the transition isomorphisms. -/
theorem stackFiniteLocallyFree_pullbackIso_of_carrier_iso {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z} (e : M₀.carrier ≅ M₁.carrier) :
    ∃ φ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M₀.pullback y ≅ M₁.pullback y,
      ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φ y) ≪≫
            stackFiniteLocallyFree_trans M₁ f =
          stackFiniteLocallyFree_trans M₀ f ≪≫ φ y' := by
  let eP : M₀.carrier.val ≅ M₁.carrier.val := (SheafOfModules.forget _).mapIso e
  let E : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      (PresheafOfModules.pushforward₀
          (Over.post (forget Z.toSchPseudofunctor) (X := y)) _).obj
          (M₀.pullback y).obj.bigPresheaf ≅
        (PresheafOfModules.pushforward₀
          (Over.post (forget Z.toSchPseudofunctor) (X := y)) _).obj
          (M₁.pullback y).obj.bigPresheaf :=
    fun y => (M₀.pullbackIso y).symm ≪≫
      (PresheafOfModules.pushforward₀ (Over.forget y) _).mapIso eP ≪≫ (M₁.pullbackIso y)
  let zOf : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (T : Over y.base),
      Z.toSchPseudofunctor.CoGrothendieck :=
    fun y T => ⟨T.left,
      (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op T.hom))).toFunctor.obj y.fiber⟩
  let liftOf : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (T : Over y.base), zOf y T ⟶ y :=
    fun y T => ⟨T.hom, 𝟙 _⟩
  have hΨnat : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck)
      {X Y : (Over y.base)ᵒᵖ} (f : X ⟶ Y)
      (s : (M₀.pullback y).obj.bigPresheaf.obj X),
      ((E y).hom.app (op (Over.mk (liftOf y Y.unop)))) ((M₀.pullback y).obj.bigPresheaf.map f s) =
        (M₁.pullback y).obj.bigPresheaf.map f
          (((E y).hom.app (op (Over.mk (liftOf y X.unop)))) s) := by
    intro y X Y f s
    let g : Y.unop ⟶ X.unop := f.unop
    let k : Y.unop.left ⟶ X.unop.left := g.left
    have hk : k ≫ X.unop.hom = Y.unop.hom := Over.w g
    have hfib_eq : (zOf y Y.unop).fiber =
        (Z.toSchPseudofunctor.map
          (X.unop.hom.op.toLoc ≫ k.op.toLoc)).toFunctor.obj y.fiber := by
      dsimp [zOf]
      rw [← hk]
      exact congrArg (fun m => (Z.toSchPseudofunctor.map m).toFunctor.obj y.fiber)
        (Quiver.Hom.comp_toLoc X.unop.hom.op k.op).symm
    let ℓ : zOf y Y.unop ⟶ zOf y X.unop :=
      ⟨k, eqToHom hfib_eq ≫
        (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc k.op.toLoc).hom.toNatTrans.app
          y.fiber⟩
    have hℓ : ℓ ≫ liftOf y X.unop = liftOf y Y.unop := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hk ?_
      have hfib : (ℓ ≫ liftOf y X.unop).fiber = eqToHom hfib_eq := by
        change (eqToHom hfib_eq ≫
              (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                k.op.toLoc).hom.toNatTrans.app y.fiber) ≫
            (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
            (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
              k.op.toLoc).inv.toNatTrans.app y.fiber =
          eqToHom hfib_eq
        have hinv :
            (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                k.op.toLoc).hom.toNatTrans.app y.fiber ≫
              (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                k.op.toLoc).inv.toNatTrans.app y.fiber =
            𝟙 _ := by
          rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
          rfl
        have hmapid :
            (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
              (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                k.op.toLoc).inv.toNatTrans.app y.fiber =
            (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
              k.op.toLoc).inv.toNatTrans.app y.fiber :=
          (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (eqToHom hfib_eq ≫ ·)
          ((congrArg (_ ≫ ·) hmapid).trans hinv)).trans (Category.comp_id _)
      refine hfib.trans ?_
      exact (Category.id_comp _).symm
    let ℓO : Over.mk (liftOf y Y.unop) ⟶ Over.mk (liftOf y X.unop) := Over.homMk ℓ hℓ
    have hpost : (Over.post (forget Z.toSchPseudofunctor) (X := y)).map ℓO = g := by
      ext
      rfl
    have hnat := congrArg (fun φ => φ.hom s) ((E y).hom.naturality ℓO.op)
    exact hnat
  let Ψ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      (M₀.pullback y).obj.bigPresheaf ≅ (M₁.pullback y).obj.bigPresheaf :=
    fun y => PresheafOfModules.isoMk
      (fun T => { hom := (E y).hom.app (op (Over.mk (liftOf y T.unop))),
                  inv := (E y).inv.app (op (Over.mk (liftOf y T.unop))),
                  hom_inv_id := by
                    exact congrArg
                      (fun φ => φ.app (op (Over.mk (liftOf y T.unop))))
                      (E y).hom_inv_id,
                  inv_hom_id := by
                    exact congrArg
                      (fun φ => φ.app (op (Over.mk (liftOf y T.unop))))
                      (E y).inv_hom_id }) (by
        intro X Y f
        apply ModuleCat.hom_ext
        ext s
        simp only [ConcreteCategory.comp_apply]
        exact hΨnat y f s)
  let φ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M₀.pullback y ≅ M₁.pullback y :=
    fun y => ObjectProperty.isoMk _
      { hom := Scheme.Modules.bigOfHom (Ψ y).hom,
        inv := Scheme.Modules.bigOfHom (Ψ y).inv,
        hom_inv_id := Functor.Faithful.map_injective
          (F := Scheme.bigPresheafFunctor y.base) (by
            rw [Functor.map_comp, Scheme.Modules.bigPresheafFunctor_map_bigOfHom,
              Scheme.Modules.bigPresheafFunctor_map_bigOfHom,
              (Scheme.bigPresheafFunctor y.base).map_id]
            exact (Ψ y).hom_inv_id),
        inv_hom_id := Functor.Faithful.map_injective
          (F := Scheme.bigPresheafFunctor y.base) (by
            rw [Functor.map_comp, Scheme.Modules.bigPresheafFunctor_map_bigOfHom,
              Scheme.Modules.bigPresheafFunctor_map_bigOfHom,
              (Scheme.bigPresheafFunctor y.base).map_id]
            exact (Ψ y).inv_hom_id) }
  have hφapp : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (T : Over y.base)
      (s : Γ((Scheme.Modules.pullback T.hom).obj (M₀.pullback y).obj, ⊤)),
      ((Scheme.Modules.pullback T.hom).map (φ y).hom.hom).app ⊤ s =
        (Ψ y).hom.app (op T) s := by
    intro y T s
    have h := Scheme.bigPresheafFunctor_map_app_apply (φ y).hom.hom T s
    rw [show (φ y).hom.hom = Scheme.Modules.bigOfHom (Ψ y).hom from rfl,
      Scheme.Modules.bigPresheafFunctor_map_bigOfHom] at h
    exact h.symm
  have hΨapp : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (T : Over y.base)
      (s : Γ((Scheme.Modules.pullback T.hom).obj (M₀.pullback y).obj, ⊤)),
      (Ψ y).hom.app (op T) s =
        (E y).hom.app (op (Over.mk (liftOf y T))) s := fun y T s => rfl
  have hEapp : ∀ (y z : Z.toSchPseudofunctor.CoGrothendieck) (q : z ⟶ y)
      (s : Γ((Scheme.Modules.pullback q.base).obj (M₀.pullback y).obj, ⊤)),
      (E y).hom.app (op (Over.mk q)) s =
        (M₁.pullbackIso y).hom.app (op (Over.mk q))
          (e.hom.val.app (op z) ((M₀.pullbackIso y).inv.app (op (Over.mk q)) s)) :=
    fun y z q s => rfl
  have htrans_app : ∀ {a b : Z.toSchPseudofunctor.CoGrothendieck}
      (M : StackFiniteLocallyFreeModule Z) (g : a ⟶ b) (W : a.base.Opens)
      (x : Γ((Scheme.Modules.pullback g.base).obj (M.pullback b).obj, W)),
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)).symm ≫
          (stackFiniteLocallyFree_trans M g).hom.hom).app W x) =
        (stackFiniteLocallyFree_transApp M g W).hom x := by
    intro a b M g W x
    have hmor : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)).symm ≫
          (stackFiniteLocallyFree_trans M g).hom.hom =
        ⟨(PresheafOfModules.isoMk (fun W' => stackFiniteLocallyFree_transApp M g W'.unop)
          (fun {_ _} h => stackFiniteLocallyFree_trans_naturality M g h)).hom⟩ := by
      change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)).symm ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)) ≫ _ = _
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (fun φ => φ.app W x) hmor
  refine ⟨φ, fun {y' y} f => ?_⟩
  apply Iso.ext
  apply (Scheme.Modules.isFiniteLocallyFree y'.base).ι.map_injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  apply ModuleCat.hom_ext
  ext s
  let V : y'.base.Opens := Vop.unop
  let y'_V : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj y'.fiber⟩
  let j_V : y'_V ⟶ y' := ⟨V.ι, 𝟙 _⟩
  let x0 : Γ((Scheme.Modules.pullback f.base).obj (M₀.pullback y).obj, V) :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y))).val.app
      (op V) s
  let x1 : Γ((Scheme.Modules.pullback f.base).obj (M₁.pullback y).obj, V) :=
    ((Scheme.Modules.pullback f.base).map (φ y).hom.hom).app V x0
  have hcancel : ∀ {S : Scheme.{u}} {F G : S.Modules}
      (h : F = G) (W : S.Opens)
      (t : Γ(F, W)), (eqToHom h.symm).app W ((eqToHom h).app W t) = t := by
    intro S F G h W t
    exact congrArg (fun φ => φ.app W t) (eqToIso h).hom_inv_id
  have hu0 : (stackFiniteLocallyFree_trans M₀ f).hom.hom.val.app (op V) s =
      (stackFiniteLocallyFree_transApp M₀ f V).hom x0 := by
    have h := htrans_app M₀ f V x0
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    rw [show (eqToHom
          (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y)).symm).app V x0 =
        s from
      hcancel (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y)) V s] at h
    exact h
  have ht1 : (((FiniteLocallyFreeSheaf.pullback f.base).map (φ y).hom).hom.val.app
        (op V) s) =
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₁.pullback y)).symm).app
        V x1 := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
    rfl
  have hu1 : (stackFiniteLocallyFree_trans M₁ f).hom.hom.val.app (op V)
        (((FiniteLocallyFreeSheaf.pullback f.base).map (φ y).hom).hom.val.app
          (op V) s) =
      (stackFiniteLocallyFree_transApp M₁ f V).hom x1 := by
    rw [ht1]
    have h := htrans_app M₁ f V x1
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have htransβ : ∀ (M : StackFiniteLocallyFreeModule Z)
      (t : Γ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj, V)),
      V.ι.pullbackSectionsLE (M.pullback y').obj V ⊤ (by simp)
          ((stackFiniteLocallyFree_transApp M f V).hom t) =
        (M.pullbackIso y').hom.app (op (Over.mk j_V))
          ((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.ι rfl V ⊤
              (by simp) t)) := by
    intro M t
    let β := V.ι.pullbackSectionsLE (M.pullback y').obj V ⊤ (by simp)
    have hβ : Function.Bijective β :=
      Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y').obj V ⊤ rfl
    change β ((Equiv.ofBijective β hβ).symm _) = _
    exact (Equiv.ofBijective β hβ).apply_symm_apply _
  have hα : Scheme.Modules.bigSectionsRestrictLE (M₁.pullback y).obj V.ι rfl V ⊤
        (by simp) x1 =
      ((Scheme.Modules.pullback (V.ι ≫ f.base)).map (φ y).hom.hom).app ⊤
        (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
          (by simp) x0) := by
    have hnatPSL := Scheme.Hom.pullbackSectionsLE_naturality V.ι
      ((Scheme.Modules.pullback f.base).obj (M₀.pullback y).obj) V ⊤ (by simp)
      (((Scheme.Modules.pullback f.base).map (φ y).hom.hom)) x0
    have hnatPC := congrArg (fun ψ => ψ.app ⊤
        (V.ι.pullbackSectionsLE ((Scheme.Modules.pullback f.base).obj (M₀.pullback y).obj)
          V ⊤ (by simp) x0))
      ((Scheme.Modules.pullbackComp V.ι f.base).hom.naturality (φ y).hom.hom)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hnatPC
    rw [Scheme.Modules.bigSectionsRestrictLE_apply,
      Scheme.Modules.bigSectionsRestrictLE_apply]
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Category.comp_id]
    rw [← hnatPSL]
    exact hnatPC
  obtain ⟨ℓ', hℓ'base, hℓ'⟩ : ∃ ℓ : zOf y (Over.mk (V.ι ≫ f.base)) ⟶ y'_V,
      ℓ.base = 𝟙 V.toScheme ∧ ℓ ≫ (j_V ≫ f) = liftOf y (Over.mk (V.ι ≫ f.base)) := by
    set g : y'_V ⟶ y := j_V ≫ f with hg
    let := Z.isGroupoid V.toScheme
    let m := (Z.toSchPseudofunctor.map (𝟙 V.toScheme).op.toLoc).toFunctor.map g.fiber
    let t := (Z.toSchPseudofunctor.mapComp g.base.op.toLoc
      (𝟙 V.toScheme).op.toLoc).hom.toNatTrans.app y.fiber
    have he : (Z.toSchPseudofunctor.map
          (liftOf y (Over.mk (V.ι ≫ f.base))).base.op.toLoc).toFunctor.obj y.fiber =
        (Z.toSchPseudofunctor.map
          ((𝟙 V.toScheme) ≫ g.base).op.toLoc).toFunctor.obj y.fiber := by
      change (Z.toSchPseudofunctor.map (V.ι ≫ f.base).op.toLoc).toFunctor.obj y.fiber =
        (Z.toSchPseudofunctor.map (𝟙 V.toScheme ≫ (V.ι ≫ f.base)).op.toLoc).toFunctor.obj
          y.fiber
      rw [Category.id_comp]
    let ℓ : zOf y (Over.mk (V.ι ≫ f.base)) ⟶ y'_V :=
      ⟨𝟙 V.toScheme, (liftOf y (Over.mk (V.ι ≫ f.base))).fiber ≫ eqToHom he ≫ t ≫ inv m⟩
    refine ⟨ℓ, rfl, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp _)
    dsimp [ℓ, m, t]
    simp
    change (liftOf y (Over.mk (V.ι ≫ f.base))).fiber ≫ eqToHom he ≫
        (Z.toSchPseudofunctor.mapComp g.base.op.toLoc
          (𝟙 V.toScheme).op.toLoc).hom.toNatTrans.app y.fiber ≫
          inv ((Z.toSchPseudofunctor.map (𝟙 V.toScheme).op.toLoc).toFunctor.map g.fiber) ≫
            (Z.toSchPseudofunctor.map (𝟙 V.toScheme).op.toLoc).toFunctor.map g.fiber ≫
              (Z.toSchPseudofunctor.mapComp g.base.op.toLoc
                (𝟙 V.toScheme).op.toLoc).inv.toNatTrans.app y.fiber =
      (liftOf y (Over.mk (V.ι ≫ f.base))).fiber ≫ eqToHom he
    simp
  have hEeq : ∀ w : Γ((Scheme.Modules.pullback (V.ι ≫ f.base)).obj (M₀.pullback y).obj, ⊤),
      (E y).hom.app (op (Over.mk (liftOf y (Over.mk (V.ι ≫ f.base))))) w =
        (E y).hom.app (op (Over.mk (j_V ≫ f))) w := by
    intro w
    let ℓO : Over.mk (liftOf y (Over.mk (V.ι ≫ f.base))) ⟶ Over.mk (j_V ≫ f) :=
      Over.homMk ℓ' hℓ'
    have hpost : (Over.post (forget Z.toSchPseudofunctor) (X := y)).map ℓO =
        𝟙 (Over.mk (V.ι ≫ f.base)) := by
      ext
      exact hℓ'base
    have hnat := congrArg (fun ψ => ψ.hom w) ((E y).hom.naturality ℓO.op)
    have hmap0 : (PresheafOfModules.pushforward₀Obj
          (Over.post (forget Z.toSchPseudofunctor) (X := y))
          (Scheme.bigRingCatSheaf y.base).obj
          (M₀.pullback y).obj.bigPresheaf).map ℓO.op w = w :=
      (congrArg (fun ψ => ψ.hom w)
        (PresheafOfModules.pushforward₀Obj_map
          (Over.post (forget Z.toSchPseudofunctor) (X := y)) _
          (M₀.pullback y).obj.bigPresheaf ℓO.op)).trans
        (((M₀.pullback y).obj.bigPresheaf.congr_map_apply
          (congrArg Quiver.Hom.op hpost) w).trans
          (congrArg (fun ψ => ψ.hom w)
            ((M₀.pullback y).obj.bigPresheaf.map_id
              (op (Over.mk (V.ι ≫ f.base))))))
    have hmap1 : (PresheafOfModules.pushforward₀Obj
          (Over.post (forget Z.toSchPseudofunctor) (X := y))
          (Scheme.bigRingCatSheaf y.base).obj
          (M₁.pullback y).obj.bigPresheaf).map ℓO.op
          ((E y).hom.app (op (Over.mk (j_V ≫ f))) w) =
        (E y).hom.app (op (Over.mk (j_V ≫ f))) w :=
      (congrArg (fun ψ => ψ.hom ((E y).hom.app (op (Over.mk (j_V ≫ f))) w))
        (PresheafOfModules.pushforward₀Obj_map
          (Over.post (forget Z.toSchPseudofunctor) (X := y)) _
          (M₁.pullback y).obj.bigPresheaf ℓO.op)).trans
        (((M₁.pullback y).obj.bigPresheaf.congr_map_apply
          (congrArg Quiver.Hom.op hpost)
          ((E y).hom.app (op (Over.mk (j_V ≫ f))) w)).trans
          (congrArg (fun ψ => ψ.hom ((E y).hom.app (op (Over.mk (j_V ≫ f))) w))
            ((M₁.pullback y).obj.bigPresheaf.map_id
              (op (Over.mk (V.ι ≫ f.base))))))
    exact (congrArg (fun t => (E y).hom.app
        (op (Over.mk (liftOf y (Over.mk (V.ι ≫ f.base))))) t) hmap0.symm).trans
      (hnat.trans hmap1)
  have hβφ : ∀ u : Γ((M₀.pullback y').obj, V),
      V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
          ((φ y').hom.hom.val.app (op V) u) =
        (Ψ y').hom.app (op (Over.mk V.ι))
          (V.ι.pullbackSectionsLE (M₀.pullback y').obj V ⊤ (by simp) u) := by
    intro u
    have h1 := Scheme.Modules.bigPresheafOpensAddEquiv_naturality (φ y').hom.hom V u
    have h2 := hφapp y' (Over.mk V.ι) ((M₀.pullback y').obj.bigPresheafOpensAddEquiv V u)
    rw [Scheme.Modules.bigPresheafOpensAddEquiv_apply,
      Scheme.Modules.bigPresheafOpensAddEquiv_apply] at h1
    rw [Scheme.Modules.bigPresheafOpensAddEquiv_apply] at h2
    exact h1.symm.trans h2
  have hβ1 : Function.Bijective
      (V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)) :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (M₁.pullback y').obj V ⊤ rfl
  apply hβ1.1
  change V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
      ((stackFiniteLocallyFree_trans M₁ f).hom.hom.val.app (op V)
        (((FiniteLocallyFreeSheaf.pullback f.base).map (φ y).hom).hom.val.app (op V) s)) =
    V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
      ((φ y').hom.hom.val.app (op V)
        ((stackFiniteLocallyFree_trans M₀ f).hom.hom.val.app (op V) s))
  have step1 : V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
        ((stackFiniteLocallyFree_trans M₁ f).hom.hom.val.app (op V)
          (((FiniteLocallyFreeSheaf.pullback f.base).map (φ y).hom).hom.val.app (op V) s)) =
      (M₁.pullbackIso y').hom.app (op (Over.mk j_V))
        (e.hom.val.app (op y'_V)
          ((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))
            (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
              (by simp) x0))) := by
    rw [hu1, htransβ M₁ x1, hα,
      show ((Scheme.Modules.pullback (V.ι ≫ f.base)).map (φ y).hom.hom).app ⊤
          (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
            (by simp) x0) =
        (Ψ y).hom.app (op (Over.mk (V.ι ≫ f.base)))
          (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
            (by simp) x0) from
        hφapp y (Over.mk (V.ι ≫ f.base))
          (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
            (by simp) x0),
      hΨapp, hEeq, hEapp]
    congr 1
    exact congrArg (fun η : (PresheafOfModules.pushforward₀ (Over.forget y)
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor
              Z.isGroupoid)).obj).obj M₁.carrier.val ⟶
        (PresheafOfModules.pushforward₀ (Over.forget y)
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor
              Z.isGroupoid)).obj).obj M₁.carrier.val =>
        (η.app (op (Over.mk (j_V ≫ f)))).hom _)
      (M₁.pullbackIso y).hom_inv_id
  have step2 : (M₁.pullbackIso y').hom.app (op (Over.mk j_V))
        (e.hom.val.app (op y'_V)
          ((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))
            (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
              (by simp) x0))) =
      V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
        ((φ y').hom.hom.val.app (op V)
          ((stackFiniteLocallyFree_trans M₀ f).hom.hom.val.app (op V) s)) := by
    rw [hu0]
    refine Eq.trans (b := (Ψ y').hom.app (op (Over.mk V.ι))
      (V.ι.pullbackSectionsLE (M₀.pullback y').obj V ⊤ (by simp)
        ((stackFiniteLocallyFree_transApp M₀ f V).hom x0))) ?_ (hβφ _).symm
    rw [hΨapp, hEapp, htransβ M₀ x0]
    simp only [show (M₀.pullbackIso y').inv.app (op (Over.mk (liftOf y' (Over.mk V.ι))))
        ((M₀.pullbackIso y').hom.app (op (Over.mk j_V))
          ((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))
            (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
              (by simp) x0))) =
      (M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))
        (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤
          (by simp) x0) from
      congrArg (fun η : (PresheafOfModules.pushforward₀ (Over.forget y')
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor
                Z.isGroupoid)).obj).obj M₀.carrier.val ⟶
          (PresheafOfModules.pushforward₀ (Over.forget y')
            (TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor
                Z.isGroupoid)).obj).obj M₀.carrier.val =>
          (η.app (op (Over.mk (liftOf y' (Over.mk V.ι))))).hom _)
        (M₀.pullbackIso y').hom_inv_id]
    rfl
  exact step1.trans step2

/-- The duals of a transition-compatible family of pullback isomorphisms are
compatible with the transition isomorphisms of the Cartesian duals. -/
theorem stackFiniteLocallyFree_dual_trans_of_pullbackIso {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M₀.pullback y ≅ M₁.pullback y)
    (hφ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φ y) ≪≫
            stackFiniteLocallyFree_trans M₁ f =
          stackFiniteLocallyFree_trans M₀ f ≪≫ φ y')
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).mapIso
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm) ≪≫
        stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M₁) f =
      stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M₀) f ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y').op).symm := by
  have htransDual : ∀ (M : StackFiniteLocallyFreeModule Z)
      {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M) f =
        FiniteLocallyFreeSheaf.pullbackDualIso f.base (M.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackFiniteLocallyFree_trans M f).op).symm := by
    intro M y' y f
    exact stackFiniteLocallyFree_trans_ofTrans _ _ _ _ f
  have hinv : (stackFiniteLocallyFree_trans M₁ f).inv ≫
        (FiniteLocallyFreeSheaf.pullback f.base).map (φ y).inv =
      (φ y').inv ≫ (stackFiniteLocallyFree_trans M₀ f).inv := by
    have h := congrArg Iso.inv (hφ f)
    simpa using h
  rw [htransDual, htransDual]
  apply Iso.ext
  have hnat := FiniteLocallyFreeSheaf.pullbackDualIso_naturality f.base (φ y).inv
  have hcomb : FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullback f.base).map (φ y).inv).op) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          ((stackFiniteLocallyFree_trans M₁ f).inv.op) =
      FiniteLocallyFreeSheaf.dualFunctor.map
          ((stackFiniteLocallyFree_trans M₀ f).inv.op) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((φ y').inv.op) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hinv]
  change (FiniteLocallyFreeSheaf.pullback f.base).map
        (FiniteLocallyFreeSheaf.dualFunctor.map (φ y).inv.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₁.pullback y)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M₁ f).inv.op =
      ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₀.pullback y)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (stackFiniteLocallyFree_trans M₀ f).inv.op) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (φ y').inv.op
  refine Eq.trans (b :=
    ((FiniteLocallyFreeSheaf.pullback f.base).map
        (FiniteLocallyFreeSheaf.dualFunctor.map (φ y).inv.op) ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₁.pullback y)).hom) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (stackFiniteLocallyFree_trans M₁ f).inv.op) ?_ ?_
  · exact (Category.assoc _ _ _).symm
  refine Eq.trans (b :=
    ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₀.pullback y)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullback f.base).map (φ y).inv).op)) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (stackFiniteLocallyFree_trans M₁ f).inv.op) ?_ ?_
  · exact congrArg (fun x => x ≫ FiniteLocallyFreeSheaf.dualFunctor.map
      (stackFiniteLocallyFree_trans M₁ f).inv.op) hnat
  refine Eq.trans (b :=
    (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₀.pullback y)).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map
          (((FiniteLocallyFreeSheaf.pullback f.base).map (φ y).inv).op) ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (stackFiniteLocallyFree_trans M₁ f).inv.op)) ?_ ?_
  · exact Category.assoc _ _ _
  refine Eq.trans (b :=
    (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₀.pullback y)).hom ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map
          (stackFiniteLocallyFree_trans M₀ f).inv.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map ((φ y').inv.op))) ?_ ?_
  · exact congrArg ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₀.pullback y)).hom ≫ ·)
      hcomb
  exact (Category.assoc _ _ _).symm

theorem stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M₀.pullback y ≅ M₁.pullback y)
    (hφ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φ y) ≪≫
            stackFiniteLocallyFree_trans M₁ f =
          stackFiniteLocallyFree_trans M₀ f ≪≫ φ y') :
    Nonempty ((stackFiniteLocallyFree_dual M₀).carrier ≅
      (stackFiniteLocallyFree_dual M₁).carrier) := by
  have htransDual : ∀ (M : StackFiniteLocallyFreeModule Z)
      {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M) f =
        FiniteLocallyFreeSheaf.pullbackDualIso f.base (M.pullback y) ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (stackFiniteLocallyFree_trans M f).op).symm := by
    intro M y' y f
    exact stackFiniteLocallyFree_trans_ofTrans _ _ _ _ f
  have hψ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M₁) f =
        stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M₀) f ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y').op).symm :=
    fun f => stackFiniteLocallyFree_dual_trans_of_pullbackIso φ hφ f
  have hψm : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
              ((M₀.pullback y).dual)).symm ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₀.pullback y) ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (stackFiniteLocallyFree_trans M₀ f).op).symm).hom.hom).app ⊤) ≫
          (((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y').op).symm).hom.hom.app ⊤)) =
        (((Scheme.Modules.pullback f.base).map
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm).hom.hom).app ⊤) ≫
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
                ((M₁.pullback y).dual)).symm ≫
              (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₁.pullback y) ≪≫
                (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                  (stackFiniteLocallyFree_trans M₁ f).op).symm).hom.hom).app ⊤)) := by
    intro y' y f
    have h1 : (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm) ≪≫
          (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₁.pullback y) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackFiniteLocallyFree_trans M₁ f).op).symm) =
        (FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₀.pullback y) ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso
              (stackFiniteLocallyFree_trans M₀ f).op).symm) ≪≫
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y').op).symm) := by
      refine Eq.trans (b := (FiniteLocallyFreeSheaf.pullback f.base).mapIso
          ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_dual M₁) f) ?_ ?_
      · exact congrArg ((FiniteLocallyFreeSheaf.pullback f.base).mapIso
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm) ≪≫ ·)
          (htransDual M₁ f).symm
      · exact (hψ f).trans (congrArg (· ≪≫
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y').op).symm)) (htransDual M₀ f))
    have h3 := congrArg (fun η => η.hom) (congrArg Iso.hom h1)
    simp only [Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom] at h3
    have h3m := congrArg (fun η => η.app ⊤) h3
    simp only [Scheme.Modules.Hom.comp_app] at h3m
    have hcancelm : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((M₀.pullback y).dual)).symm).app ⊤) ≫
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((M₀.pullback y).dual))).app ⊤) = 𝟙 _ :=
      congrArg (fun η => η.app ⊤)
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          ((M₀.pullback y).dual))).inv_hom_id
    have hmid : ((((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((M₀.pullback y).dual)).symm).app ⊤) ≫
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((M₀.pullback y).dual))).app ⊤)) ≫
        (((Scheme.Modules.pullback f.base).map
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm).hom.hom).app ⊤)) =
        (((Scheme.Modules.pullback f.base).map
            ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm).hom.hom).app ⊤) := by
      rw [hcancelm]; exact Category.id_comp _
    simp only [Scheme.Modules.Hom.comp_app, Category.assoc] at h3m ⊢
    refine Eq.trans (b := ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((M₀.pullback y).dual)).symm).app ⊤) ≫
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
              ((M₀.pullback y).dual))).app ⊤) ≫
          (((Scheme.Modules.pullback f.base).map
              ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm).hom.hom).app ⊤) ≫
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
              ((M₁.pullback y).dual)).symm).app ⊤) ≫
          ((FiniteLocallyFreeSheaf.pullbackDualIso f.base (M₁.pullback y) ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso
                (stackFiniteLocallyFree_trans M₁ f).op).symm).hom.hom.app ⊤)) ?_ ?_
    · exact congrArg (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            ((M₀.pullback y).dual)).symm).app ⊤) ≫ ·) h3m.symm
    simp only [← Category.assoc, hcancelm, Category.id_comp] <;> rfl
  let ψ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
      (M₀.pullback y).dual ≅ (M₁.pullback y).dual :=
    fun y => (FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ y).op).symm
  let ψm : ∀ X : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      ((M₀.pullback X.unop).dual).obj.val.obj (op ⊤) ≅
        ((M₁.pullback X.unop).dual).obj.val.obj (op ⊤) :=
    fun X => { hom := (ψ X.unop).hom.hom.val.app (op ⊤)
               inv := (ψ X.unop).inv.hom.val.app (op ⊤)
               hom_inv_id := congrArg
                 (fun η : (M₀.pullback X.unop).dual ⟶ (M₀.pullback X.unop).dual =>
                   η.hom.val.app (op ⊤))
                 (ψ X.unop).hom_inv_id
               inv_hom_id := congrArg
                 (fun η : (M₁.pullback X.unop).dual ⟶ (M₁.pullback X.unop).dual =>
                   η.hom.val.app (op ⊤))
                 (ψ X.unop).inv_hom_id }
  have hpres : (stackFiniteLocallyFree_dual M₀).carrier.val ≅
      (stackFiniteLocallyFree_dual M₁).carrier.val :=
    PresheafOfModules.isoMk ψm (by
      intro X Y α
      apply ModuleCat.hom_ext
      ext s
      let t : Γ((Scheme.Modules.pullback α.unop.base).obj
          ((M₀.pullback X.unop).dual).obj, ⊤) :=
        α.unop.base.pullbackSections ((M₀.pullback X.unop).dual).obj ⊤
          (s : Γ(((M₀.pullback X.unop).dual).obj, ⊤))
      have hnatsec := Scheme.Hom.pullbackSections_naturality α.unop.base
        ((M₀.pullback X.unop).dual).obj ⊤
        ((FiniteLocallyFreeSheaf.dualFunctor.mapIso (φ X.unop).op).symm).hom.hom
        (s : Γ(((M₀.pullback X.unop).dual).obj, ⊤))
      have key1 := congrArg (fun μ => μ t) (hψm α.unop)
      have key2 := congrArg (fun w => (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base ((M₁.pullback X.unop).dual)).symm) ≫ (FiniteLocallyFreeSheaf.pullbackDualIso α.unop.base (M₁.pullback X.unop) ≪≫ (FiniteLocallyFreeSheaf.dualFunctor.mapIso (stackFiniteLocallyFree_trans M₁ α.unop).op).symm).hom.hom).app ⊤) w) hnatsec
      exact key1.trans key2)
  refine ⟨?_⟩
  exact { hom := ⟨hpres.hom⟩
          inv := ⟨hpres.inv⟩
          hom_inv_id := SheafOfModules.hom_ext hpres.hom_inv_id
          inv_hom_id := SheafOfModules.hom_ext hpres.inv_hom_id }

/-- An isomorphism of the carriers of two Cartesian finite locally free modules on
the big fppf site dualizes to an isomorphism of the small étale realizations of
their Cartesian duals. -/
@[blueprint "stackFiniteLocallyFree_dual_toEtale_of_carrier_iso"]
theorem stackFiniteLocallyFree_dual_toEtale_of_carrier_iso {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z} (e : M₀.carrier ≅ M₁.carrier) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual M₀) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual M₁)) := by
  obtain ⟨φ, hφ⟩ := stackFiniteLocallyFree_pullbackIso_of_carrier_iso e
  obtain ⟨d⟩ := stackFiniteLocallyFree_dual_carrierIso_of_pullbackIso φ hφ
  refine ⟨{ hom := stackFiniteLocallyFree_toEtaleMap d.hom,
             inv := stackFiniteLocallyFree_toEtaleMap d.inv,
             hom_inv_id := ?_,
             inv_hom_id := ?_ }⟩
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, d.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  · rw [← stackFiniteLocallyFree_toEtaleMap_comp, d.inv_hom_id,
      stackFiniteLocallyFree_toEtaleMap_id]

end HodgeAtoms.Stack
