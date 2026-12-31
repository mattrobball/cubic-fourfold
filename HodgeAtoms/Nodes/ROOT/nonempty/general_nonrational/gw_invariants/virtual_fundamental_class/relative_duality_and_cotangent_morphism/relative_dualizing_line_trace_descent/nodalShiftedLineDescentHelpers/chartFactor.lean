module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.def.stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "CellF(" A "," B ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := A) (G := B)) f g

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option backward.isDefEq.respectTransparency false in
/-- Lifting a cone `(a : schemeStack Q ⟶ X, b : Q ⟶ U.base, θ)` through `U.cartesian`
produces a scheme map `m : Q ⟶ U.curve`, `m ≫ U.family = b`, and a full 2-cell
`eX : (schemeStackMap m).vcomp U.toCurve ≅ a` coherent over `S`. -/
theorem exists_nodalChart_factor {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f)
    {Q : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack Q) X) (b : Q ⟶ U.base)
    (θ : Cell(schemeStack Q, S; a.vcomp f, (schemeStackMap b).vcomp U.toBase)) :
    ∃ (m : Q ⟶ U.curve) (hm : m ≫ U.family = b)
      (eX : Cell(schemeStack Q, X; (schemeStackMap m).vcomp U.toCurve, a)),
      ∀ (R : Scheme.{u}) (q : R ⟶ Q),
        (f.app ⟨op R⟩).toFunctor.map
            ((eX.hom.as.app ⟨op R⟩).toNatTrans.app ⟨⟨q⟩⟩) ≫
          (θ.hom.as.app ⟨op R⟩).toNatTrans.app ⟨⟨q⟩⟩ =
        (U.cartesian.comm.hom.as.app ⟨op R⟩).toNatTrans.app
            (((schemeStackMap m).app ⟨op R⟩).toFunctor.obj ⟨⟨q⟩⟩) ≫
          (U.toBase.app ⟨op R⟩).toFunctor.map
            (Discrete.eqToHom (by
              change (((schemeStackMap U.family).app ⟨op R⟩).toFunctor.obj
                (((schemeStackMap m).app ⟨op R⟩).toFunctor.obj ⟨⟨q⟩⟩)).down.as =
                (((schemeStackMap b).app ⟨op R⟩).toFunctor.obj ⟨⟨q⟩⟩).down.as
              rw [schemeStackMap_def, schemeStackMap_def, schemeStackMap_def]
              change (q ≫ m) ≫ U.family = q ≫ b
              rw [Category.assoc, hm])) := by
  let pt : ∀ {Q C : Scheme.{u}}, (Q ⟶ C) →
      (schemeStack C).toSchPseudofunctor.obj ⟨op Q⟩ :=
    fun {Q C} k => ULift.up (Discrete.mk k)
  have cellOfEq : ∀ {X Y : StackInGroupoids.{u}} {g₁ g₂ : StackInGroupoids.Hom X Y}
      (h : g₁ = g₂), Cell(X, Y; g₁, g₂) := by
    intro X Y g₁ g₂ h
    exact @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) _ _ h
  have disc_hom_eq : ∀ {Q C : Scheme.{u}}
      {a b : (schemeStack C).toSchPseudofunctor.obj ⟨op Q⟩}
      (φ ψ : a ⟶ b), φ = ψ := by
    intro Q C a b φ ψ
    cases φ; cases ψ; rfl
  have schemeStackMap_app_obj : ∀ {A B T : Scheme.{u}} (g : A ⟶ B) (q : T ⟶ A),
      ((schemeStackMap g).app ⟨op T⟩).toFunctor.obj (pt q) = pt (q ≫ g) := by
    intro A B T g q
    rw [schemeStackMap_def]
    rfl
  have liftCompFst_hom_app : ∀ {A B C D : SchPseudofunctor.{u}}
      (α : A ⟶ C) (β : B ⟶ C) (a : D ⟶ A) (b : D ⟶ B)
      (e : CellF(D, C; a ≫ α, b ≫ β)) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : D.obj X),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β a b e).hom.as.app X).toNatTrans.app k =
        𝟙 _ := by
    intro A B C D α β a b e X k
    rfl
  have liftCompFst_inv_app : ∀ {A B C D : SchPseudofunctor.{u}}
      (α : A ⟶ C) (β : B ⟶ C) (a : D ⟶ A) (b : D ⟶ B)
      (e : CellF(D, C; a ≫ α, b ≫ β)) (X : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : D.obj X),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β a b e).inv.as.app X).toNatTrans.app k =
        𝟙 _ := by
    intro A B C D α β a b e X k
    rfl
  let LU : (schemeStack U.curve).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f U.toBase :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f U.toBase U.toCurve
      (schemeStackMap U.family) U.cartesian.comm
  have hLU : ∀ t : LocallyDiscrete Scheme.{u}ᵒᵖ, (LU.app t).toFunctor.IsEquivalence := by
    rintro ⟨t⟩
    let G := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨t⟩).toFunctor (U.toBase.app ⟨t⟩).toFunctor
      ((schemeStack U.curve).toSchPseudofunctor.obj ⟨t⟩)).obj
      { fst := (U.toCurve.app ⟨t⟩).toFunctor
        snd := ((schemeStackMap U.family).app ⟨t⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.cartesian.comm ⟨t⟩) }
    have hG : G.IsEquivalence :=
      HodgeAtoms.Stack.isEquivalence_of_twoCartesianSquareAt U.cartesian.comm U.cartesian rfl t
    let eG : G ≅ (LU.app ⟨t⟩).toFunctor :=
      NatIso.ofComponents (fun x =>
        CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (f.app ⟨t⟩).toFunctor.map (𝟙 _) ≫
              (U.cartesian.comm.hom.as.app ⟨t⟩).toNatTrans.app x =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.cartesian.comm ⟨t⟩)).app x).hom ≫
              (U.toBase.app ⟨t⟩).toFunctor.map (𝟙 _)
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
            CategoryTheory.Functor.map_id, Category.id_comp]
          exact (Category.comp_id _).symm))
        (fun m => by
          apply CategoricalPullback.hom_ext <;>
            exact (Category.comp_id _).trans (Category.id_comp _).symm)
    exact @Functor.isEquivalence_of_iso _ _ _ _ G (LU.app ⟨t⟩).toFunctor eG hG
  let eU : Bicategory.Equivalence (schemeStack U.curve).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f U.toBase) :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ LU hLU
  have eU_hom : eU.hom = LU := rfl
  let counitLU := (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) eU.inv
      (eqToIso eU_hom.symm)) ≪≫ eU.counit
  let h : (schemeStack Q).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f U.toBase :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f U.toBase a (schemeStackMap b) θ
  let ψ : (schemeStack Q).toSchPseudofunctor ⟶ (schemeStack U.curve).toSchPseudofunctor :=
    h ≫ eU.inv
  obtain ⟨m, ⟨η⟩⟩ := exists_schemeStackMap_iso ψ
  let γ : CellF((schemeStack Q).toSchPseudofunctor,
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f U.toBase;
      (schemeStackMap m : (schemeStack Q).toSchPseudofunctor ⟶ _) ≫ LU, h) :=
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) η.symm LU) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) h eU.inv LU) ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h counitLU) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h)
  let γSnd : CellF((schemeStack Q).toSchPseudofunctor,
      (schemeStack U.base).toSchPseudofunctor;
      (schemeStackMap m).vcomp (schemeStackMap U.family), schemeStackMap b) :=
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap m)
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f U.toBase U.toCurve
          (schemeStackMap U.family) U.cartesian.comm).symm) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap m) LU
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f U.toBase)).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f U.toBase)) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f U.toBase a (schemeStackMap b) θ
  have hm : m ≫ U.family = b :=
    eq_of_schemeStackMap_iso (cellOfEq (schemeStackMap_comp_eq m U.family) ≪≫ γSnd)
  let eX : Cell(schemeStack Q, X; (schemeStackMap m).vcomp U.toCurve, a) :=
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap m)
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f U.toBase U.toCurve
          (schemeStackMap U.family) U.cartesian.comm).symm) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap m) LU
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f U.toBase)).symm ≪≫
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γ
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f U.toBase)) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f U.toBase a (schemeStackMap b) θ
  refine ⟨m, hm, eX, fun R q => ?_⟩
  let γq : (show CategoricalPullback (f.app ⟨op R⟩).toFunctor
        (U.toBase.app ⟨op R⟩).toFunctor from
      ((schemeStackMap m ≫ (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f U.toBase
        U.toCurve (schemeStackMap U.family) U.cartesian.comm)).app ⟨op R⟩).toFunctor.obj (pt q)) ⟶
      (show CategoricalPullback (f.app ⟨op R⟩).toFunctor
        (U.toBase.app ⟨op R⟩).toFunctor from
      (h.app ⟨op R⟩).toFunctor.obj (pt q)) :=
    (γ.hom.as.app ⟨op R⟩).toNatTrans.app (pt q)
  have hw := γq.w
  have hfst : ((eX.hom.as.app ⟨op R⟩).toNatTrans.app (pt q)) = γq.fst := by
    dsimp only [eX, LU] at *
    simp [liftCompFst_hom_app, liftCompFst_inv_app]
    erw [Category.id_comp, Category.comp_id]
    rfl
  have hsnd : γq.snd = Discrete.eqToHom (by
      change (((schemeStackMap U.family).app ⟨op R⟩).toFunctor.obj
        (((schemeStackMap m).app ⟨op R⟩).toFunctor.obj (pt q))).down.as =
        (((schemeStackMap b).app ⟨op R⟩).toFunctor.obj (pt q)).down.as
      rw [schemeStackMap_app_obj, schemeStackMap_app_obj, schemeStackMap_app_obj, Category.assoc, hm]) :=
    disc_hom_eq _ _
  rw [hfst]
  rw [hsnd] at hw
  dsimp only [h, LU] at hw ⊢
  exact hw

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of curve lifts into a nodal chart. -/
theorem nodalChart_curveMap_eq {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f)
    {Q : Scheme.{u}} (m₁ m₂ : Q ⟶ U.curve) (hB : m₁ ≫ U.family = m₂ ≫ U.family)
    (eX : ((U.toCurve.app ⟨op Q⟩).toFunctor.obj (ULift.up (Discrete.mk m₁))) ≅
      ((U.toCurve.app ⟨op Q⟩).toFunctor.obj (ULift.up (Discrete.mk m₂))))
    (hcoh : (f.app ⟨op Q⟩).toFunctor.map eX.hom ≫
        (U.cartesian.comm.hom.as.app ⟨op Q⟩).toNatTrans.app (ULift.up (Discrete.mk m₂)) =
      (U.cartesian.comm.hom.as.app ⟨op Q⟩).toNatTrans.app (ULift.up (Discrete.mk m₁)) ≫
        (U.toBase.app ⟨op Q⟩).toFunctor.map
          (Discrete.eqToHom (by
            change (((schemeStackMap U.family).app ⟨op Q⟩).toFunctor.obj
              (ULift.up (Discrete.mk m₁))).down.as =
              (((schemeStackMap U.family).app ⟨op Q⟩).toFunctor.obj
              (ULift.up (Discrete.mk m₂))).down.as
            rw [schemeStackMap_def]
            change m₁ ≫ U.family = m₂ ≫ U.family
            exact hB))) :
    m₁ = m₂ := by
  let pt : ∀ {T C : Scheme.{u}}, (T ⟶ C) →
      (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩ :=
    fun {T C} k => ULift.up (Discrete.mk k)
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    (f.app ⟨op Q⟩).toFunctor (U.toBase.app ⟨op Q⟩).toFunctor
    ((schemeStack U.curve).toSchPseudofunctor.obj ⟨op Q⟩)).obj
    { fst := (U.toCurve.app ⟨op Q⟩).toFunctor
      snd := ((schemeStackMap U.family).app ⟨op Q⟩).toFunctor
      iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.cartesian.comm ⟨op Q⟩) }
  have : F.IsEquivalence :=
    HodgeAtoms.Stack.isEquivalence_of_twoCartesianSquareAt U.cartesian.comm U.cartesian rfl (op Q)
  let φ : F.obj (pt m₁) ⟶ F.obj (pt m₂) :=
    { fst := eX.hom
      snd := Discrete.eqToHom (by
        change (((schemeStackMap U.family).app ⟨op Q⟩).toFunctor.obj (pt m₁)).down.as =
          (((schemeStackMap U.family).app ⟨op Q⟩).toFunctor.obj (pt m₂)).down.as
        rw [schemeStackMap_def]
        change m₁ ≫ U.family = m₂ ≫ U.family
        exact hB)
      w := by
        change (f.app ⟨op Q⟩).toFunctor.map eX.hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.cartesian.comm ⟨op Q⟩)).app
              (pt m₂)).hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp U.cartesian.comm ⟨op Q⟩)).app
            (pt m₁)).hom ≫ _
        simpa only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          using hcoh }
  let k : pt m₁ ⟶ pt m₂ := F.preimage φ
  exact Discrete.eq_of_hom k

end HodgeAtoms

