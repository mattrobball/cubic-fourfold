module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardForgetZero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api


public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

variable {Base : Scheme.{0}} {X Y W : StackInGroupoids.{0}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (L : StructureSheafLinearPicardStack J O P) (q : C)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ (P.over q).CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base.left))
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (b : ∀ w, (V.obj w).base.left ≅ E.obj ((map u).obj ((map ρ).obj w)))

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardForgetZero
    (τ : map u ⋙ E ⟶ (Functor.const _).obj q)
    (β : ∀ w, (V.obj w).base ≅ (Over.lift (map u ⋙ E) τ).obj ((map ρ).obj w))
    (hb : ∀ w, (β w).hom.left = (b w).hom)
    (R : C ⥤ P.CoGrothendieck) (R' : Over q ⥤ (P.over q).CoGrothendieck)
    (hR : IsPicardUnitSection L R) (hR' : IsPicardUnitSection (chartPicardRestrictedLinear q P L) R')
    (d0' : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := V.obj w
      letI := (chartPicardRestrictedLinear q P L).monoidal y.base
      V.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅
        ⟨y.base, 𝟙_ ((P.over q).obj ⟨op y.base⟩)⟩)
    (δ' : map B.zeroSection ⋙ V ≅ map (𝟙 Y.toSchPseudofunctor) ⋙ Over.lift (map u ⋙ E) τ ⋙ R')
    (heq' : ∀ w, HEq (d0' w).hom (δ'.hom.app ((map ρ).obj w) ≫ R'.map (β w).inv)) :
    let Ψ := sliceTotalComparison P q ⋙
      CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
    ∃ δ : map B.zeroSection ⋙ (V ⋙ Ψ) ≅ map u ⋙ E ⋙ R,
      ∀ w, HEq (Ψ.map (d0' w).hom) (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv) := by
  have heq_eq_over : ∀ {X' X'' Y' Y'' : (P.over q).CoGrothendieck} {a : X' ⟶ Y'} {b' : X'' ⟶ Y''}
      (hX : X' = X'') (hY : Y' = Y''), HEq a b' →
      a = eqToHom hX ≫ b' ≫ eqToHom hY.symm := by
    intro X' X'' Y' Y'' a b' hX hY he
    cases hX
    cases hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq he
  have heq_eq_P : ∀ {X' X'' Y' Y'' : P.CoGrothendieck} {a : X' ⟶ Y'} {b' : X'' ⟶ Y''}
      (hX : X' = X'') (hY : Y' = Y''), HEq a b' →
      a = eqToHom hX ≫ b' ≫ eqToHom hY.symm := by
    intro X' X'' Y' Y'' a b' hX hY he
    cases hX
    cases hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq he
  have heq_of_eqToHom_comp_P : ∀ {X' Y' Z' : P.CoGrothendieck} (a : X' ⟶ Y')
      (h : Y' = Z'), HEq (a ≫ eqToHom h) a := by
    intro X' Y' Z' a h
    cases h
    simp only [eqToHom_refl, Category.comp_id]
    exact HEq.rfl
  let Ψ : (P.over q).CoGrothendieck ⥤ P.CoGrothendieck :=
    sliceTotalComparison P q ⋙
      CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q
  have hΨmap : ∀ {x y : (P.over q).CoGrothendieck} (f : x ⟶ y),
      Ψ.map f = (coGrothendieckPrecomp (Over.forget q) P).map f :=
    fun f => sliceTotalComparison_map_left P q f
  have map_eqToHomΨ : ∀ {x y : (P.over q).CoGrothendieck} (h : x = y),
      Ψ.map (eqToHom h) = eqToHom (congrArg Ψ.obj h) := by
    intro x y h
    cases h
    simp
  have eqToHom_eqP : ∀ {X' Y' : P.CoGrothendieck} (h1 h2 : X' = Y'),
      eqToHom h1 = eqToHom h2 := by
    intro X' Y' h1 h2
    cases h1
    cases h2
    rfl
  have hcancelP : ∀ {X' Y' : P.CoGrothendieck} (h : X' = Y'),
      eqToHom h.symm ≫ eqToHom h = 𝟙 Y' := by
    intro X' Y' h
    rw [eqToHom_trans]
    exact (eqToHom_eqP _ (Eq.refl _)).trans (eqToHom_refl _ (Eq.refl _))
  let unitEq : ∀ c' : Over q, (coGrothendieckPrecomp (Over.forget q) P).obj
      ⟨c', @MonoidalCategoryStruct.tensorUnit _ _
        ((chartPicardRestrictedLinear q P L).monoidal c').toMonoidalCategoryStruct⟩ =
      ⟨c'.left, @MonoidalCategoryStruct.tensorUnit _ _
        (L.monoidal c'.left).toMonoidalCategoryStruct⟩ :=
    fun c' => congrArg (fun M : MonoidalCategory (P.obj ⟨op c'.left⟩) =>
      (⟨c'.left, @MonoidalCategoryStruct.tensorUnit _ _ M.toMonoidalCategoryStruct⟩ :
        P.CoGrothendieck)) (chartPicardRestrictedLinear_monoidal q P L c')
  let η : ∀ c' : Over q, Ψ.obj (R'.obj c') ≅ R.obj c'.left :=
    fun c' => (eqToIso (congrArg Ψ.obj (hR'.obj c')) ≪≫ eqToIso (unitEq c')) ≪≫
      (eqToIso (hR.obj c'.left)).symm
  have η_hom : ∀ c' : Over q, (η c').hom =
      (eqToHom (congrArg Ψ.obj (hR'.obj c')) ≫ eqToHom (unitEq c')) ≫
        eqToHom (hR.obj c'.left).symm :=
    fun c' => rfl
  have ηnat : ∀ {c' d' : Over q} (f : c' ⟶ d'),
      Ψ.map (R'.map f) ≫ (η d').hom = (η c').hom ≫ R.map ((Over.forget q).map f) := by
    intro c' d' f
    have h1 := heq_eq_over (hR'.obj c') (hR'.obj d') (hR'.map f)
    have h2 := heq_eq_P (hR.obj c'.left) (hR.obj d'.left) (hR.map ((Over.forget q).map f))
    rw [η_hom, η_hom, h1, h2, Functor.map_comp, Functor.map_comp,
      map_eqToHomΨ, map_eqToHomΨ, hΨmap]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg Ψ.obj (hR'.obj d')).symm)
        (eqToHom (congrArg Ψ.obj (hR'.obj d'))), hcancelP, Category.id_comp,
      ← Category.assoc (eqToHom (hR.obj c'.left).symm) (eqToHom (hR.obj c'.left)),
      hcancelP, Category.id_comp]
    rw [← Category.assoc ((coGrothendieckPrecomp (Over.forget q) P).map
          (Pseudofunctor.CoGrothendieck.Hom.mk (F := P.over q)
            (X := ⟨c', @MonoidalCategoryStruct.tensorUnit _ _
              ((chartPicardRestrictedLinear q P L).monoidal c').toMonoidalCategoryStruct⟩)
            (Y := ⟨d', @MonoidalCategoryStruct.tensorUnit _ _
              ((chartPicardRestrictedLinear q P L).monoidal d').toMonoidalCategoryStruct⟩) f _))
        (eqToHom (unitEq d')) (eqToHom (hR.obj d'.left).symm),
      ← Category.assoc (eqToHom (unitEq c'))
        (Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
          (X := ⟨c'.left, @MonoidalCategoryStruct.tensorUnit _ _
            (L.monoidal c'.left).toMonoidalCategoryStruct⟩)
          (Y := ⟨d'.left, @MonoidalCategoryStruct.tensorUnit _ _
            (L.monoidal d'.left).toMonoidalCategoryStruct⟩) ((Over.forget q).map f) _)
        (eqToHom (hR.obj d'.left).symm)]
    apply congrArg (fun φ => eqToHom (congrArg Ψ.obj (hR'.obj c')) ≫ φ ≫
      eqToHom (hR.obj d'.left).symm)
    have hh := heq_eq_P (unitEq c') (unitEq d')
      (chartPicardRestrictedLinear_unitArrow q P L f)
    rw [hh, Category.assoc, Category.assoc, hcancelP, Category.comp_id]
    rfl
  let δapp : ∀ z : Y.toSchPseudofunctor.CoGrothendieck,
      (map B.zeroSection ⋙ (V ⋙ Ψ)).obj z ≅ (map u ⋙ E ⋙ R).obj z :=
    fun z => Ψ.mapIso (δ'.app z) ≪≫
      η ((Over.lift (map u ⋙ E) τ).obj ((map (𝟙 Y.toSchPseudofunctor)).obj z))
  have hδapp_hom : ∀ z : Y.toSchPseudofunctor.CoGrothendieck, (δapp z).hom =
      Ψ.map (δ'.app z).hom ≫
        (η ((Over.lift (map u ⋙ E) τ).obj ((map (𝟙 Y.toSchPseudofunctor)).obj z))).hom :=
    fun z => rfl
  have δnat : ∀ {z w : Y.toSchPseudofunctor.CoGrothendieck} (g : z ⟶ w),
      (map B.zeroSection ⋙ (V ⋙ Ψ)).map g ≫ (δapp w).hom =
        (δapp z).hom ≫ (map u ⋙ E ⋙ R).map g := by
    intro z w g
    have hmapid : (map (𝟙 Y.toSchPseudofunctor)).map g = g :=
      Pseudofunctor.CoGrothendieck.map_id_map g
    have hη := ηnat ((Over.lift (map u ⋙ E) τ).map ((map (𝟙 Y.toSchPseudofunctor)).map g))
    rw [hmapid] at hη
    have hnat' := δ'.hom.naturality g
    calc (map B.zeroSection ⋙ (V ⋙ Ψ)).map g ≫ (δapp w).hom
        = Ψ.map ((map B.zeroSection ⋙ V).map g ≫ (δ'.app w).hom) ≫
            (η ((Over.lift (map u ⋙ E) τ).obj ((map (𝟙 Y.toSchPseudofunctor)).obj w))).hom := by
          simp only [hδapp_hom, Functor.comp_map, Functor.map_comp, Category.assoc]
      _ = Ψ.map ((δ'.app z).hom ≫
            R'.map ((Over.lift (map u ⋙ E) τ).map ((map (𝟙 Y.toSchPseudofunctor)).map g))) ≫
            (η ((Over.lift (map u ⋙ E) τ).obj ((map (𝟙 Y.toSchPseudofunctor)).obj w))).hom :=
          congrArg (· ≫ _) (congrArg Ψ.map hnat')
      _ = (δapp z).hom ≫ (map u ⋙ E ⋙ R).map g := by
          simp only [hδapp_hom, Functor.map_comp, Functor.comp_map, Category.assoc]
          rw [hmapid, hη]
          rfl
  let δ : map B.zeroSection ⋙ (V ⋙ Ψ) ≅ map u ⋙ E ⋙ R := NatIso.ofComponents δapp δnat
  have hδhom : ∀ z : Y.toSchPseudofunctor.CoGrothendieck, δ.hom.app z =
      Ψ.map (δ'.app z).hom ≫
        (η ((Over.lift (map u ⋙ E) τ).obj ((map (𝟙 Y.toSchPseudofunctor)).obj z))).hom :=
    fun z => rfl
  refine ⟨δ, fun w => ?_⟩
  have hβinv : (Over.forget q).map (β w).inv = (b w).inv := by
    apply (cancel_mono (b w).hom).mp
    have h1 : (β w).inv.left ≫ (β w).hom.left =
        𝟙 (((Over.lift (map u ⋙ E) τ).obj ((map ρ).obj w)).left) :=
      congrArg Over.Hom.left (β w).inv_hom_id
    rw [hb w] at h1
    show (β w).inv.left ≫ (b w).hom = (b w).inv ≫ (b w).hom
    rw [h1]
    exact ((b w).inv_hom_id).symm
  have hηβ := ηnat (β w).inv
  rw [hβinv] at hηβ
  have srcEq : (d0' w).hom = δ'.hom.app ((map ρ).obj w) ≫ R'.map (β w).inv ≫
      eqToHom (hR'.obj (V.obj w).base) := by
    have hh := heq_eq_over rfl (hR'.obj (V.obj w).base).symm (heq' w)
    simpa using hh
  have key : Ψ.map (d0' w).hom ≫ eqToHom (unitEq (V.obj w).base) =
      (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv) ≫
        eqToHom (hR.obj (V.obj w).base.left) := by
    calc Ψ.map (d0' w).hom ≫ eqToHom (unitEq (V.obj w).base)
        = Ψ.map (δ'.hom.app ((map ρ).obj w) ≫ R'.map (β w).inv ≫
            eqToHom (hR'.obj (V.obj w).base)) ≫ eqToHom (unitEq (V.obj w).base) := by
          rw [srcEq]
      _ = Ψ.map (δ'.hom.app ((map ρ).obj w)) ≫ Ψ.map (R'.map (β w).inv) ≫
            eqToHom (congrArg Ψ.obj (hR'.obj (V.obj w).base)) ≫
            eqToHom (unitEq (V.obj w).base) := by
          simp only [Functor.map_comp, map_eqToHomΨ, Category.assoc]
      _ = Ψ.map (δ'.hom.app ((map ρ).obj w)) ≫
            ((η ((Over.lift (map u ⋙ E) τ).obj ((map ρ).obj w))).hom ≫
              R.map (b w).inv) ≫ eqToHom (hR.obj (V.obj w).base.left) := by
          rw [← hηβ, η_hom (V.obj w).base]
          simp only [Category.assoc]
          rw [hcancelP, Category.comp_id]
      _ = (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv) ≫
            eqToHom (hR.obj (V.obj w).base.left) := by
          show Ψ.map (δ'.app ((map ρ).obj w)).hom ≫
              ((η ((Over.lift (map u ⋙ E) τ).obj
                ((map (𝟙 Y.toSchPseudofunctor)).obj ((map ρ).obj w)))).hom ≫
                R.map (b w).inv) ≫ eqToHom (hR.obj (V.obj w).base.left) =
            (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv) ≫
              eqToHom (hR.obj (V.obj w).base.left)
          rw [hδhom]
          simp only [Category.assoc]
  have h1 := (heq_of_eqToHom_comp_P (Ψ.map (d0' w).hom) (unitEq (V.obj w).base)).symm
  have h2 := heq_of_eqToHom_comp_P (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv)
    (hR.obj (V.obj w).base.left)
  exact (h1.trans (heq_of_eq key)).trans h2

end HodgeAtoms.Stack.CotangentLocal
