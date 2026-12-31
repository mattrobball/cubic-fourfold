module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_model
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

open HodgeAtoms.Cones
open TauCeti.Stack.twoFiberProduct (fst snd)
namespace HodgeAtoms.Stack
namespace CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardSiteReflect {Base : Scheme.{0}} {X Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (B : PointedContractingA1Action Y W ρ pY)
    {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : C ≌ D) (he : e.functor.inducedTopology K = J)
    (S : Sheaf J CommRingCat.{1}) (O : Sheaf K CommRingCat.{1})
    (θ : S.obj ≅ e.functor.op ⋙ O.obj)
    (Q : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (M : StructureSheafLinearPicardStack K O Q)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    let P := e.functor.op.toPseudofunctor.comp Q
    let Ψ := coGrothendieckPrecomp e.functor Q
    let L := (linearPicard_siteEquivalence e he S O θ Q M).choose
    ∀ (R : C ⥤ P.CoGrothendieck) (R' : D ⥤ Q.CoGrothendieck)
      (V : W.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
      (b : ∀ w, (V.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
      (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) → S.obj.obj (op (V.obj w).base)),
      IsPicardUnitSection L R → IsPicardUnitSection M R' →
      ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Q) B M (E ⋙ e.functor) u R'
        (V ⋙ Ψ) (fun w => e.functor.mapIso (b w))
        (fun w t => θ.hom.app (op (V.obj w).base) (r w t)) →
      ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := P) B L E u R V b r := by
  intro P Ψ L R R' V b r hLunit hMunit source
  obtain ⟨_hiso, ⟨hscalar⟩, hmono, _hsymm, hrestrMonoidal, hRestr, hOneC, hZeroC, hMulC,
    _hEps⟩ := (linearPicard_siteEquivalence e he S O θ Q M).choose_spec
  haveI : Ψ.IsEquivalence := coGrothendieckPrecomp_isEquivalence e.functor Q
  have eqToHom_eqQ : ∀ {a b : Q.CoGrothendieck} (h1 h2 : a = b),
      eqToHom h1 = eqToHom h2 := by
    intro a b h1 h2
    cases h1
    cases h2
    rfl
  have eqToHom_eqP : ∀ {a b : P.CoGrothendieck} (h1 h2 : a = b),
      eqToHom h1 = eqToHom h2 := by
    intro a b h1 h2
    cases h1
    cases h2
    rfl
  have eqToHom_eqD : ∀ {a b : D} (h1 h2 : a = b), eqToHom h1 = eqToHom h2 := by
    intro a b h1 h2
    cases h1
    cases h2
    rfl
  have eqToHom_eqC : ∀ {a b : C} (h1 h2 : a = b), eqToHom h1 = eqToHom h2 := by
    intro a b h1 h2
    cases h1
    cases h2
    rfl
  have eqToHom_eqFiberQ : ∀ {b : D} {a a' : Q.obj ⟨op b⟩} (h1 h2 : a = a'),
      eqToHom h1 = eqToHom h2 := by
    intro b a a' h1 h2
    cases h1
    cases h2
    rfl
  have eqToHom_eqFiberP : ∀ {c : C} {a a' : P.obj ⟨op c⟩} (h1 h2 : a = a'),
      eqToHom h1 = eqToHom h2 := by
    intro c a a' h1 h2
    cases h1
    cases h2
    rfl
  have heq_eqP : ∀ {X X' Y Y' : P.CoGrothendieck} {a : X ⟶ Y} {b' : X' ⟶ Y'}
      (hX : X = X') (hY : Y = Y'), HEq a b' →
      a = eqToHom hX ≫ b' ≫ eqToHom hY.symm := by
    intro X X' Y Y' a b' hX hY h
    cases hX
    cases hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq h
  have heq_eqQ : ∀ {X X' Y Y' : Q.CoGrothendieck} {a : X ⟶ Y} {b' : X' ⟶ Y'}
      (hX : X = X') (hY : Y = Y'), HEq a b' →
      a = eqToHom hX ≫ b' ≫ eqToHom hY.symm := by
    intro X X' Y Y' a b' hX hY h
    cases hX
    cases hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq h
  have heq_eqFiberQ : ∀ {b : D} {X X' Y Y' : Q.obj ⟨op b⟩} {a : X ⟶ Y} {b' : X' ⟶ Y'}
      (hX : X = X') (hY : Y = Y'), HEq a b' →
      a = eqToHom hX ≫ b' ≫ eqToHom hY.symm := by
    intro b X X' Y Y' a b' hX hY h
    cases hX
    cases hY
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq h
  have heq_of_eqToHom_compP : ∀ {X Y Z : P.CoGrothendieck} (a : X ⟶ Y)
      (h : Y = Z), HEq (a ≫ eqToHom h) a := by
    intro X Y Z a h
    cases h
    simp only [eqToHom_refl, Category.comp_id]
    exact HEq.rfl
  have eqToHom_appP : ∀ {c : C} {F G : P.obj ⟨op c⟩ ⥤ P.obj ⟨op c⟩}
      {x : P.obj ⟨op c⟩} (h : F = G),
      (eqToHom h).app x = eqToHom (congrArg (fun H => H.obj x) h) := by
    intro c F G x h
    cases h
    simp
  have map_eqToHomΨ : ∀ {x y : P.CoGrothendieck} (h : x = y),
      Ψ.map (eqToHom h) = eqToHom (congrArg Ψ.obj h) := by
    intro x y h
    cases h
    simp
  have base_eqToHomQ : ∀ {x y : Q.CoGrothendieck} (h : x = y),
      (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
    intro x y h
    cases h
    simp
  have base_eqToHomP : ∀ {x y : P.CoGrothendieck} (h : x = y),
      (eqToHom h).base = eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
    intro x y h
    cases h
    simp
  have Ψmap_base : ∀ {x y : P.CoGrothendieck} (f : x ⟶ y),
      (Ψ.map f).base = e.functor.map f.base := by
    intro x y f
    have h := congrArg Pseudofunctor.CoGrothendieck.Hom.base
      (coGrothendieckPrecomp_map e.functor Q f)
    exact h
  have Ψmap_fiber : ∀ {x y : P.CoGrothendieck} (f : x ⟶ y),
      (Ψ.map f).fiber = f.fiber := fun f => coGrothendieckPrecomp_map_fiber e.functor Q f
  have ιmapΨ : ∀ {c : C} {x y : Q.obj ⟨op (e.functor.obj c)⟩} (f : x ⟶ y),
      Ψ.map ((Pseudofunctor.CoGrothendieck.ι P c).map f) =
        (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj c)).map f :=
    fun f => coGrothendieckPrecomp_ι e.functor Q _ f
  have θnat : ∀ {c d : C} (g : d ⟶ c) (s : S.obj.obj (op c)),
      θ.hom.app (op d) (S.obj.map g.op s) =
        O.obj.map (e.functor.map g).op (θ.hom.app (op c) s) := by
    intro c d g s
    have h2 := congrArg (fun φ : S.obj.obj (op c) ⟶ O.obj.obj (op (e.functor.obj d)) =>
      φ.hom s) (θ.hom.naturality g.op)
    simp only [CommRingCat.comp_apply, Functor.comp_map] at h2
    exact h2
  have θinv_nat : ∀ {c d : C} (g : d ⟶ c) (t : O.obj.obj (op (e.functor.obj c))),
      θ.inv.app (op d) (O.obj.map (e.functor.map g).op t) =
        S.obj.map g.op (θ.inv.app (op c) t) := by
    intro c d g t
    have h2 := congrArg (fun φ : O.obj.obj (op (e.functor.obj c)) ⟶ S.obj.obj (op d) =>
      φ.hom t) (θ.inv.naturality g.op)
    simp only [CommRingCat.comp_apply, Functor.comp_map] at h2
    exact h2
  have θinv_θ : ∀ (c : C) (s : S.obj.obj (op c)),
      θ.inv.app (op c) (θ.hom.app (op c) s) = s := by
    intro c s
    have h2 := congrArg (fun φ : S.obj.obj (op c) ⟶ S.obj.obj (op c) => φ.hom s)
      (congrArg (fun α => α.app (op c)) θ.hom_inv_id)
    simp only [NatTrans.comp_app, NatTrans.id_app, CommRingCat.comp_apply] at h2
    exact h2
  let compAt : ∀ (y : P.CoGrothendieck) (a : S.obj.obj (op y.base)),
      Ψ.obj ⟨y.base, (L.scalar y.base a).obj y.fiber⟩ ≅
        ⟨e.functor.obj y.base,
          (M.scalar (e.functor.obj y.base) (θ.hom.app (op y.base) a)).obj y.fiber⟩ :=
    fun y a => (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj y.base)).mapIso
      (eqToIso (congrArg (fun F => F.obj y.fiber) (hscalar y.base a)))
  have compAt_hom : ∀ (y : P.CoGrothendieck) (a : S.obj.obj (op y.base)),
      (compAt y a).hom = (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj y.base)).map
        (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base a))) :=
    fun y a => rfl
  have compAt_inv_hom : ∀ (y : P.CoGrothendieck) (a : S.obj.obj (op y.base)),
      (compAt y a).inv = (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj y.base)).map
        (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base a).symm)) :=
    fun y a => rfl
  have compAt_base : ∀ (y : P.CoGrothendieck) (a : S.obj.obj (op y.base)),
      (compAt y a).hom.base = 𝟙 (e.functor.obj y.base) := by
    intro y a
    rw [compAt_hom]
    rfl
  have compAt_inv_base : ∀ (y : P.CoGrothendieck) (a : S.obj.obj (op y.base)),
      (compAt y a).inv.base = 𝟙 (e.functor.obj y.base) := by
    intro y a
    rw [compAt_inv_hom]
    rfl
  let unitAt : ∀ (y : P.CoGrothendieck),
      Ψ.obj ⟨y.base, @MonoidalCategoryStruct.tensorUnit _ _
        (L.monoidal y.base).toMonoidalCategoryStruct⟩ ≅
        ⟨e.functor.obj y.base, @MonoidalCategoryStruct.tensorUnit _ _
          (M.monoidal (e.functor.obj y.base)).toMonoidalCategoryStruct⟩ :=
    fun y => (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj y.base)).mapIso
      (eqToIso (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj y.base)⟩) =>
        @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono y.base)))
  have unitAt_hom : ∀ (y : P.CoGrothendieck), (unitAt y).hom =
      (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj y.base)).map
        (eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj y.base)⟩) =>
          @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono y.base))) :=
    fun y => rfl
  have unitAt_inv_hom : ∀ (y : P.CoGrothendieck), (unitAt y).inv =
      (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj y.base)).map
        (eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj y.base)⟩) =>
          @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono y.base).symm)) :=
    fun y => rfl
  have unitAt_base : ∀ (y : P.CoGrothendieck),
      (unitAt y).hom.base = 𝟙 (e.functor.obj y.base) := by
    intro y
    rw [unitAt_hom]
    rfl
  have unitAt_inv_base : ∀ (y : P.CoGrothendieck),
      (unitAt y).inv.base = 𝟙 (e.functor.obj y.base) := by
    intro y
    rw [unitAt_inv_hom]
    rfl
  let ρRapp : ∀ c : C, Ψ.obj (R.obj c) ≅ R'.obj (e.functor.obj c) :=
    fun c => eqToIso (congrArg Ψ.obj (hLunit.obj c)) ≪≫
      unitAt ⟨c, @MonoidalCategoryStruct.tensorUnit _ _
        (L.monoidal c).toMonoidalCategoryStruct⟩ ≪≫
      (eqToIso (hMunit.obj (e.functor.obj c))).symm
  have ρRapp_hom : ∀ c : C, (ρRapp c).hom =
      eqToHom (congrArg Ψ.obj (hLunit.obj c)) ≫
        (unitAt ⟨c, @MonoidalCategoryStruct.tensorUnit _ _
          (L.monoidal c).toMonoidalCategoryStruct⟩).hom ≫
        eqToHom (hMunit.obj (e.functor.obj c)).symm :=
    fun c => rfl
  have map_eqToHomFiberQ : ∀ {b b' : D} (F : Q.obj ⟨op b⟩ ⥤ Q.obj ⟨op b'⟩)
      {u v : Q.obj ⟨op b⟩} (h : u = v),
      F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
    intro b b' F u v h
    cases h
    simp
  have ρRnat : ∀ {c d : C} (f : c ⟶ d),
      Ψ.map (R.map f) ≫ (ρRapp d).hom = (ρRapp c).hom ≫ R'.map (e.functor.map f) := by
    intro c d f
    have hRmap := heq_eqP (hLunit.obj c) (hLunit.obj d) (hLunit.map f)
    have hR'map := heq_eqQ (hMunit.obj (e.functor.obj c)) (hMunit.obj (e.functor.obj d))
      (hMunit.map (e.functor.map f))
    have gen : ∀ (ic ic' : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩))
        (jc jc' : MonoidalCategory (Q.obj ⟨op (e.functor.obj c)⟩))
        (I : @Functor.Monoidal _ _ ic _ _ jc (Q.map (e.functor.map f).op.toLoc).toFunctor)
        (h1 : ic = ic') (h2 : jc = jc'),
        eqToHom (congrArg (fun I => @MonoidalCategoryStruct.tensorUnit _ _
          I.toMonoidalCategoryStruct) h2) ≫
          @Functor.LaxMonoidal.ε _ _ ic' _ _ jc' _
            (cast (congrArg (fun p : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) ×
              MonoidalCategory (Q.obj ⟨op (e.functor.obj c)⟩) =>
              @Functor.Monoidal _ _ p.1 _ _ p.2
                (Q.map (e.functor.map f).op.toLoc).toFunctor) (congrArg₂ Prod.mk h1 h2)) I).toLaxMonoidal =
        @Functor.LaxMonoidal.ε _ _ ic _ _ jc _ I.toLaxMonoidal ≫
          ((Q.map (e.functor.map f).op.toLoc).toFunctor).map
            (eqToHom (congrArg (fun I => @MonoidalCategoryStruct.tensorUnit _ _
              I.toMonoidalCategoryStruct) h1)) := by
      intro ic ic' jc jc' I h1 h2
      cases h1
      cases h2
      simp
    have hI : cast (congrArg (fun p : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) ×
        MonoidalCategory (Q.obj ⟨op (e.functor.obj c)⟩) =>
        @Functor.Monoidal _ _ p.1 _ _ p.2 (Q.map (e.functor.map f).op.toLoc).toFunctor)
        (congrArg₂ Prod.mk (hmono d) (hmono c))) (L.restrictionMonoidal f.op.toLoc) =
        M.restrictionMonoidal (e.functor.map f).op.toLoc :=
      eq_of_heq ((cast_heq _ _).trans (hrestrMonoidal f.op.toLoc))
    have hgen := gen (L.monoidal d) (M.monoidal (e.functor.obj d)) (L.monoidal c)
      (M.monoidal (e.functor.obj c)) (L.restrictionMonoidal f.op.toLoc) (hmono d) (hmono c)
    rw [map_eqToHomFiberQ, hI] at hgen
    have hεeq : (@Functor.LaxMonoidal.ε _ _ (L.monoidal d) _ _ (L.monoidal c)
        (P.map f.op.toLoc).toFunctor (L.restrictionMonoidal f.op.toLoc).toLaxMonoidal) =
        eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj c)⟩) =>
          @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono c)) ≫
        (@Functor.LaxMonoidal.ε _ _ (M.monoidal (e.functor.obj d)) _
          _ (M.monoidal (e.functor.obj c)) (Q.map (e.functor.map f).op.toLoc).toFunctor
          (M.restrictionMonoidal (e.functor.map f).op.toLoc).toLaxMonoidal) ≫
        eqToHom (congrArg (fun Z => ((Q.map (e.functor.map f).op.toLoc).toFunctor).obj Z)
          (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) =>
            @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono d))).symm := by
      calc (@Functor.LaxMonoidal.ε _ _ (L.monoidal d) _ _ (L.monoidal c)
            (P.map f.op.toLoc).toFunctor (L.restrictionMonoidal f.op.toLoc).toLaxMonoidal)
          = (@Functor.LaxMonoidal.ε _ _ (L.monoidal d) _ _ (L.monoidal c)
            (Q.map (e.functor.map f).op.toLoc).toFunctor
            (L.restrictionMonoidal f.op.toLoc).toLaxMonoidal) := rfl
        _ = ((@Functor.LaxMonoidal.ε _ _ (L.monoidal d) _ _ (L.monoidal c)
            (Q.map (e.functor.map f).op.toLoc).toFunctor
            (L.restrictionMonoidal f.op.toLoc).toLaxMonoidal) ≫
            eqToHom (congrArg (fun Z => ((Q.map (e.functor.map f).op.toLoc).toFunctor).obj Z)
              (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) =>
                @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono d)))) ≫
            eqToHom (congrArg (fun Z => ((Q.map (e.functor.map f).op.toLoc).toFunctor).obj Z)
              (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) =>
                @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono d))).symm := by
          rw [Category.assoc, eqToHom_trans, eqToHom_eqFiberQ _ (Eq.refl _), eqToHom_refl,
            Category.comp_id]
        _ = (eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj c)⟩) =>
              @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono c)) ≫
            (@Functor.LaxMonoidal.ε _ _ (M.monoidal (e.functor.obj d)) _
              _ (M.monoidal (e.functor.obj c)) (Q.map (e.functor.map f).op.toLoc).toFunctor
              (M.restrictionMonoidal (e.functor.map f).op.toLoc).toLaxMonoidal)) ≫
            eqToHom (congrArg (fun Z => ((Q.map (e.functor.map f).op.toLoc).toFunctor).obj Z)
              (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) =>
                @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono d))).symm := by
          rw [← hgen]
        _ = eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj c)⟩) =>
              @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono c)) ≫
            (@Functor.LaxMonoidal.ε _ _ (M.monoidal (e.functor.obj d)) _
              _ (M.monoidal (e.functor.obj c)) (Q.map (e.functor.map f).op.toLoc).toFunctor
              (M.restrictionMonoidal (e.functor.map f).op.toLoc).toLaxMonoidal) ≫
            eqToHom (congrArg (fun Z => ((Q.map (e.functor.map f).op.toLoc).toFunctor).obj Z)
              (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) =>
                @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono d))).symm :=
          Category.assoc _ _ _
    have hcore : Ψ.map (Pseudofunctor.CoGrothendieck.Hom.mk f
          (@Functor.LaxMonoidal.ε _ _ (L.monoidal d) _ _ (L.monoidal c)
            (P.map f.op.toLoc).toFunctor (L.restrictionMonoidal f.op.toLoc).toLaxMonoidal)) ≫
        (unitAt ⟨d, @MonoidalCategoryStruct.tensorUnit _ _
          (L.monoidal d).toMonoidalCategoryStruct⟩).hom =
      (unitAt ⟨c, @MonoidalCategoryStruct.tensorUnit _ _
        (L.monoidal c).toMonoidalCategoryStruct⟩).hom ≫
        Pseudofunctor.CoGrothendieck.Hom.mk (e.functor.map f)
          (@Functor.LaxMonoidal.ε _ _ (M.monoidal (e.functor.obj d)) _
            _ (M.monoidal (e.functor.obj c)) (Q.map (e.functor.map f).op.toLoc).toFunctor
            (M.restrictionMonoidal (e.functor.map f).op.toLoc).toLaxMonoidal) := by
      rw [unitAt_hom, unitAt_hom,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq]
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Ψmap_base _) ?_
      show (@Functor.LaxMonoidal.ε _ _ (L.monoidal d) _ _ (L.monoidal c)
          (P.map f.op.toLoc).toFunctor (L.restrictionMonoidal f.op.toLoc).toLaxMonoidal) ≫
        ((Q.map (e.functor.map f).op.toLoc).toFunctor).map
          (eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj d)⟩) =>
            @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono d))) =
        (eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj c)⟩) =>
            @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct) (hmono c)) ≫
          (@Functor.LaxMonoidal.ε _ _ (M.monoidal (e.functor.obj d)) _
            _ (M.monoidal (e.functor.obj c)) (Q.map (e.functor.map f).op.toLoc).toFunctor
            (M.restrictionMonoidal (e.functor.map f).op.toLoc).toLaxMonoidal)) ≫
          eqToHom (Eq.refl (((Q.map (e.functor.map f).op.toLoc).toFunctor).obj
            (@MonoidalCategoryStruct.tensorUnit _ _
              (M.monoidal (e.functor.obj d)).toMonoidalCategoryStruct)))
      rw [map_eqToHomFiberQ, hεeq]
      simp only [eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans]
    have hcancelL : eqToHom (congrArg Ψ.obj (hLunit.obj d).symm) ≫
        eqToHom (congrArg Ψ.obj (hLunit.obj d)) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_eqQ _ (Eq.refl _), eqToHom_refl]
    have hcancelM : eqToHom (hMunit.obj (e.functor.obj c)).symm ≫
        eqToHom (hMunit.obj (e.functor.obj c)) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_eqQ _ (Eq.refl _), eqToHom_refl]
    have hL2 : Ψ.map (Pseudofunctor.CoGrothendieck.Hom.mk f
          (@Functor.LaxMonoidal.ε _ _ (L.monoidal d) _ _ (L.monoidal c)
            (P.map f.op.toLoc).toFunctor (L.restrictionMonoidal f.op.toLoc).toLaxMonoidal)) ≫
        (unitAt ⟨d, @MonoidalCategoryStruct.tensorUnit _ _
          (L.monoidal d).toMonoidalCategoryStruct⟩).hom ≫
        eqToHom (hMunit.obj (e.functor.obj d)).symm =
      (unitAt ⟨c, @MonoidalCategoryStruct.tensorUnit _ _
        (L.monoidal c).toMonoidalCategoryStruct⟩).hom ≫
        Pseudofunctor.CoGrothendieck.Hom.mk (e.functor.map f)
          (@Functor.LaxMonoidal.ε _ _ (M.monoidal (e.functor.obj d)) _
            _ (M.monoidal (e.functor.obj c)) (Q.map (e.functor.map f).op.toLoc).toFunctor
            (M.restrictionMonoidal (e.functor.map f).op.toLoc).toLaxMonoidal) ≫
        eqToHom (hMunit.obj (e.functor.obj d)).symm := by
      rw [← Category.assoc, hcore, Category.assoc]
    rw [hRmap, hR'map]
    simp only [Functor.map_comp, map_eqToHomΨ, ρRapp_hom, Category.assoc]
    rw [← Category.assoc (eqToHom (congrArg Ψ.obj (hLunit.obj d).symm))
        (eqToHom (congrArg Ψ.obj (hLunit.obj d)))
        ((unitAt ⟨d, @MonoidalCategoryStruct.tensorUnit _ _
          (L.monoidal d).toMonoidalCategoryStruct⟩).hom ≫
          eqToHom (hMunit.obj (e.functor.obj d)).symm), hcancelL, Category.id_comp,
      ← Category.assoc (eqToHom (hMunit.obj (e.functor.obj c)).symm)
        (eqToHom (hMunit.obj (e.functor.obj c)))
        (Pseudofunctor.CoGrothendieck.Hom.mk (e.functor.map f)
          (@Functor.LaxMonoidal.ε _ _ (M.monoidal (e.functor.obj d)) _
            _ (M.monoidal (e.functor.obj c)) (Q.map (e.functor.map f).op.toLoc).toFunctor
            (M.restrictionMonoidal (e.functor.map f).op.toLoc).toLaxMonoidal) ≫
          eqToHom (hMunit.obj (e.functor.obj d)).symm), hcancelM, Category.id_comp,
      hL2]
  let ρR : R ⋙ Ψ ≅ e.functor ⋙ R' := NatIso.ofComponents ρRapp ρRnat
  obtain ⟨d', d0', δ', hb1, hb2, heq', hcoh', hunitmul'⟩ := source.comparisons
  let d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      V.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
        ⟨(V.obj w).base, (L.scalar (V.obj w).base (r w t)).obj (V.obj w).fiber⟩ :=
    fun w t => Ψ.preimageIso (d' w t ≪≫ (compAt (V.obj w) (r w t)).symm)
  have hdMap : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      Ψ.map (d w t).hom ≫ (compAt (V.obj w) (r w t)).hom = (d' w t).hom := by
    intro w t
    have h1 : Ψ.map (d w t).hom = (d' w t).hom ≫ (compAt (V.obj w) (r w t)).inv := by
      show Ψ.map (Ψ.preimageIso (d' w t ≪≫ (compAt (V.obj w) (r w t)).symm)).hom = _
      rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
    rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let d0 : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      V.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅
        ⟨(V.obj w).base, @MonoidalCategoryStruct.tensorUnit _ _
          (L.monoidal (V.obj w).base).toMonoidalCategoryStruct⟩ :=
    fun w => Ψ.preimageIso (d0' w ≪≫ (unitAt (V.obj w)).symm)
  have hd0Map : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      Ψ.map (d0 w).hom ≫ (unitAt (V.obj w)).hom = (d0' w).hom := by
    intro w
    have h1 : Ψ.map (d0 w).hom = (d0' w).hom ≫ (unitAt (V.obj w)).inv := by
      show Ψ.map (Ψ.preimageIso (d0' w ≪≫ (unitAt (V.obj w)).symm)).hom = _
      rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
    rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let δapp : ∀ z : Y.toSchPseudofunctor.CoGrothendieck,
      (map B.zeroSection ⋙ V).obj z ≅ (map u ⋙ E ⋙ R).obj z :=
    fun z => Ψ.preimageIso (δ'.app z ≪≫ (ρRapp ((map u ⋙ E).obj z)).symm)
  have hδapp_map : ∀ z : Y.toSchPseudofunctor.CoGrothendieck,
      Ψ.map (δapp z).hom = (δ'.app z).hom ≫ (ρRapp ((map u ⋙ E).obj z)).inv := by
    intro z
    show Ψ.map (Ψ.preimageIso (δ'.app z ≪≫ (ρRapp ((map u ⋙ E).obj z)).symm)).hom = _
    rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom]
  have δnat : ∀ {z w : Y.toSchPseudofunctor.CoGrothendieck} (g : z ⟶ w),
      (map B.zeroSection ⋙ V).map g ≫ (δapp w).hom =
        (δapp z).hom ≫ (map u ⋙ E ⋙ R).map g := by
    intro z w g
    have hρ := ρRnat ((map u ⋙ E).map g)
    have hρ2 : Ψ.map ((map u ⋙ E ⋙ R).map g) =
        (ρRapp ((map u ⋙ E).obj z)).hom ≫
          R'.map (e.functor.map ((map u ⋙ E).map g)) ≫
          (ρRapp ((map u ⋙ E).obj w)).inv := by
      calc Ψ.map ((map u ⋙ E ⋙ R).map g) = Ψ.map (R.map ((map u ⋙ E).map g)) := rfl
        _ = (Ψ.map (R.map ((map u ⋙ E).map g)) ≫
            (ρRapp ((map u ⋙ E).obj w)).hom) ≫ (ρRapp ((map u ⋙ E).obj w)).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = ((ρRapp ((map u ⋙ E).obj z)).hom ≫
            R'.map (e.functor.map ((map u ⋙ E).map g))) ≫
            (ρRapp ((map u ⋙ E).obj w)).inv := by
          rw [hρ]
        _ = (ρRapp ((map u ⋙ E).obj z)).hom ≫
            R'.map (e.functor.map ((map u ⋙ E).map g)) ≫
            (ρRapp ((map u ⋙ E).obj w)).inv := Category.assoc _ _ _
    apply Ψ.map_injective
    calc Ψ.map ((map B.zeroSection ⋙ V).map g ≫ (δapp w).hom)
        = (map B.zeroSection ⋙ (V ⋙ Ψ)).map g ≫
          ((δ'.app w).hom ≫ (ρRapp ((map u ⋙ E).obj w)).inv) := by
          simp only [Functor.map_comp, Functor.comp_map, hδapp_map]
      _ = (((map B.zeroSection ⋙ (V ⋙ Ψ)).map g ≫ (δ'.app w).hom) ≫
          (ρRapp ((map u ⋙ E).obj w)).inv) := (Category.assoc _ _ _).symm
      _ = (((δ'.app z).hom ≫ (map u ⋙ (E ⋙ e.functor) ⋙ R').map g) ≫
          (ρRapp ((map u ⋙ E).obj w)).inv) := by
          show (((map B.zeroSection ⋙ (V ⋙ Ψ)).map g ≫ δ'.hom.app w) ≫
              (ρRapp ((map u ⋙ E).obj w)).inv) =
            ((δ'.hom.app z ≫ (map u ⋙ (E ⋙ e.functor) ⋙ R').map g) ≫
              (ρRapp ((map u ⋙ E).obj w)).inv)
          rw [δ'.hom.naturality g]
      _ = Ψ.map ((δapp z).hom ≫ (map u ⋙ E ⋙ R).map g) := by
          rw [Functor.map_comp, hδapp_map, hρ2]
          simp only [Functor.comp_map, Category.assoc]
          rw [← Category.assoc ((ρRapp _).inv) ((ρRapp _).hom) _, Iso.inv_hom_id,
            Category.id_comp]
  let δ : map B.zeroSection ⋙ V ≅ map u ⋙ E ⋙ R := NatIso.ofComponents δapp δnat
  have hScaledMap : ∀ {x y : P.CoGrothendieck} (f : x ⟶ y)
      (s : S.obj.obj (op y.base)) (r' : S.obj.obj (op x.base))
      (hr : r' = S.obj.map f.base.op s),
      Ψ.map (normalPicardScaledArrowFrom L f s r' hr) ≫ (compAt y s).hom =
        (compAt x r').hom ≫ normalPicardScaledArrowFrom M (Ψ.map f)
          (θ.hom.app (op y.base) s) (θ.hom.app (op x.base) r')
          (by rw [hr]; exact θnat f.base s) := by
    intro x y f s r' hr
    have hρ : O.obj.map (e.functor.map f.base).op (θ.hom.app (op y.base) s) =
        θ.hom.app (op x.base) (S.obj.map f.base.op s) := (θnat f.base s).symm
    have hclause := hRestr f.base s y.fiber hρ hscalar
    have hinvL : (L.scalarRestriction f.base s).inv.app y.fiber ≫
        (L.scalarRestriction f.base s).hom.app y.fiber = 𝟙 _ := by
      have h := congrArg (fun α => α.app y.fiber) (L.scalarRestriction f.base s).inv_hom_id
      simpa using h
    have hinvM : (M.scalarRestriction (e.functor.map f.base)
        (θ.hom.app (op y.base) s)).hom.app y.fiber ≫
        (M.scalarRestriction (e.functor.map f.base)
        (θ.hom.app (op y.base) s)).inv.app y.fiber =
        𝟙 (((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj
          ((M.scalar (e.functor.obj y.base) (θ.hom.app (op y.base) s)).obj y.fiber)) := by
      have h := congrArg (fun α => α.app y.fiber)
        (M.scalarRestriction (e.functor.map f.base) (θ.hom.app (op y.base) s)).hom_inv_id
      simpa using h
    have heqF : eqToHom (congrArg (fun F : P.obj ⟨op y.base⟩ ⥤ P.obj ⟨op y.base⟩ => ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj (F.obj y.fiber))
        (hscalar y.base s)) =
        ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).map
          (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base s))) := by
      rw [map_eqToHomFiberQ]
    have hcore : eqToHom (congrArg (fun F =>
        F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))
        (hscalar x.base (S.obj.map f.base.op s))) ≫
        eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
          (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
        (M.scalarRestriction (e.functor.map f.base)
          (θ.hom.app (op y.base) s)).inv.app y.fiber =
      (L.scalarRestriction f.base s).inv.app y.fiber ≫
        ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).map
          (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base s))) := by
      calc eqToHom (congrArg (fun F =>
            F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))
            (hscalar x.base (S.obj.map f.base.op s))) ≫
            eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
              (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
            (M.scalarRestriction (e.functor.map f.base)
              (θ.hom.app (op y.base) s)).inv.app y.fiber
          = ((L.scalarRestriction f.base s).inv.app y.fiber ≫
            (L.scalarRestriction f.base s).hom.app y.fiber) ≫
            eqToHom (congrArg (fun F =>
              F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))
              (hscalar x.base (S.obj.map f.base.op s))) ≫
            eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
              (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
            (M.scalarRestriction (e.functor.map f.base)
              (θ.hom.app (op y.base) s)).inv.app y.fiber := by
            rw [hinvL, Category.id_comp]
        _ = (L.scalarRestriction f.base s).inv.app y.fiber ≫
            ((L.scalarRestriction f.base s).hom.app y.fiber ≫
              eqToHom (congrArg (fun F =>
                F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))
                (hscalar x.base (S.obj.map f.base.op s)))) ≫
            eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
              (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
            (M.scalarRestriction (e.functor.map f.base)
              (θ.hom.app (op y.base) s)).inv.app y.fiber := by
            simp only [Category.assoc]
        _ = (L.scalarRestriction f.base s).inv.app y.fiber ≫
            (eqToHom (congrArg (fun F : P.obj ⟨op y.base⟩ ⥤ P.obj ⟨op y.base⟩ => ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj (F.obj y.fiber))
              (hscalar y.base s)) ≫
            (M.scalarRestriction (e.functor.map f.base)
              (θ.hom.app (op y.base) s)).hom.app y.fiber ≫
            eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
              (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hρ)) ≫
            eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
              (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
            (M.scalarRestriction (e.functor.map f.base)
              (θ.hom.app (op y.base) s)).inv.app y.fiber := by
            rw [hclause]
        _ = (L.scalarRestriction f.base s).inv.app y.fiber ≫
            eqToHom (congrArg (fun F : P.obj ⟨op y.base⟩ ⥤ P.obj ⟨op y.base⟩ => ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj (F.obj y.fiber))
              (hscalar y.base s)) ≫
            ((M.scalarRestriction (e.functor.map f.base)
              (θ.hom.app (op y.base) s)).hom.app y.fiber ≫
            (eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
              (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hρ) ≫
            (eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
              (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
            (M.scalarRestriction (e.functor.map f.base)
              (θ.hom.app (op y.base) s)).inv.app y.fiber))) := by
            simp only [Category.assoc]
        _ = (L.scalarRestriction f.base s).inv.app y.fiber ≫
            eqToHom (congrArg (fun F : P.obj ⟨op y.base⟩ ⥤ P.obj ⟨op y.base⟩ => ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj (F.obj y.fiber))
              (hscalar y.base s)) := by
            have hcancel1 : eqToHom (congrArg (fun a =>
                ((M.scalar (e.functor.obj x.base) a).obj
                  (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hρ) ≫
                eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
                  (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) =
                𝟙 _ := by
              rw [eqToHom_trans, eqToHom_eqFiberQ _ (Eq.refl _), eqToHom_refl]
            have hstep : eqToHom (congrArg (fun a =>
                ((M.scalar (e.functor.obj x.base) a).obj
                  (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hρ) ≫
                eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
                  (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
                (M.scalarRestriction (e.functor.map f.base)
                  (θ.hom.app (op y.base) s)).inv.app y.fiber =
                (M.scalarRestriction (e.functor.map f.base)
                  (θ.hom.app (op y.base) s)).inv.app y.fiber := by
              rw [← Category.assoc, hcancel1, Category.id_comp]
            simp only [hstep, hinvM]
            rw [Category.comp_id]
        _ = (L.scalarRestriction f.base s).inv.app y.fiber ≫
            ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).map
              (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base s))) := by
            rw [heqF]
    have hrO' : θ.hom.app (op x.base) r' =
        O.obj.map (e.functor.map f.base).op (θ.hom.app (op y.base) s) := by
      rw [hr]
      exact θnat f.base s
    have hnat1' : (L.scalar x.base r').map f.fiber ≫
        eqToHom (congrArg (fun F =>
          F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber)) (hscalar x.base r')) =
        eqToHom (congrArg (fun F => F.obj x.fiber) (hscalar x.base r')) ≫
          (M.scalar (e.functor.obj x.base) (θ.hom.app (op x.base) r')).map f.fiber := by
      have h2 := (eqToIso (hscalar x.base r')).hom.naturality f.fiber
      simp only [show (eqToIso (hscalar x.base r')).hom = eqToHom (hscalar x.base r') from rfl,
        eqToHom_appP] at h2
      exact h2
    have hchain : eqToHom (congrArg (fun a => ((L.scalar x.base a).obj
          (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hr) ≫
        eqToHom (congrArg (fun F =>
          F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))
          (hscalar x.base (S.obj.map f.base.op s))) ≫
        eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
          (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) =
      eqToHom (congrArg (fun F =>
          F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber)) (hscalar x.base r')) ≫
        eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
          (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hrO') := by
      simp only [eqToHom_trans]
    rw [compAt_hom, compAt_hom,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq,
      congrArg Ψ.map (normalPicardScaledArrowFrom_eq L f s r' hr),
      normalPicardScaledArrowFrom_eq]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    show ((L.scalar x.base r').map f.fiber ≫
        eqToHom (congrArg (fun a => ((L.scalar x.base a).obj
          (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hr) ≫
        (L.scalarRestriction f.base s).inv.app y.fiber) ≫
        ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).map
          (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base s))) =
      (eqToHom (congrArg (fun F => F.obj x.fiber) (hscalar x.base r')) ≫
        ((M.scalar (e.functor.obj x.base) (θ.hom.app (op x.base) r')).map f.fiber ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj y.fiber)))
            (by rw [hr]; exact θnat f.base s)) ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber)) ≫
        eqToHom (Eq.refl (((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj
          ((M.scalar (e.functor.obj y.base) (θ.hom.app (op y.base) s)).obj y.fiber)))
    calc ((L.scalar x.base r').map f.fiber ≫
          eqToHom (congrArg (fun a => ((L.scalar x.base a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hr) ≫
          (L.scalarRestriction f.base s).inv.app y.fiber) ≫
          ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).map
            (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base s)))
        = (L.scalar x.base r').map f.fiber ≫
          (eqToHom (congrArg (fun a => ((L.scalar x.base a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hr) ≫
          (L.scalarRestriction f.base s).inv.app y.fiber ≫
          ((Q.map (e.functor.map f.base).op.toLoc).toFunctor).map
            (eqToHom (congrArg (fun F => F.obj y.fiber) (hscalar y.base s)))) := by
          simp only [Category.assoc]
      _ = (L.scalar x.base r').map f.fiber ≫
          (eqToHom (congrArg (fun a => ((L.scalar x.base a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hr) ≫
          (eqToHom (congrArg (fun F =>
            F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))
            (hscalar x.base (S.obj.map f.base.op s))) ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s)) ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber) ) := by
          rw [← hcore]
      _ = (L.scalar x.base r').map f.fiber ≫
          ((eqToHom (congrArg (fun a => ((L.scalar x.base a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hr) ≫
          eqToHom (congrArg (fun F =>
            F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))
            (hscalar x.base (S.obj.map f.base.op s))) ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) (θnat f.base s))) ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber ) := by
          simp only [Category.assoc]
      _ = (L.scalar x.base r').map f.fiber ≫
          (eqToHom (congrArg (fun F =>
            F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber)) (hscalar x.base r')) ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hrO')) ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber := by
          rw [hchain]
      _ = ((L.scalar x.base r').map f.fiber ≫
          eqToHom (congrArg (fun F =>
            F.obj (((P.map f.base.op.toLoc).toFunctor).obj y.fiber)) (hscalar x.base r'))) ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hrO') ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber := by
          simp only [Category.assoc]
      _ = (eqToHom (congrArg (fun F => F.obj x.fiber) (hscalar x.base r')) ≫
          (M.scalar (e.functor.obj x.base) (θ.hom.app (op x.base) r')).map f.fiber) ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hrO') ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber := by
          rw [hnat1']
      _ = eqToHom (congrArg (fun F => F.obj x.fiber) (hscalar x.base r')) ≫
          ((M.scalar (e.functor.obj x.base) (θ.hom.app (op x.base) r')).map f.fiber ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((P.map f.base.op.toLoc).toFunctor).obj y.fiber))) hrO') ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber) := by
          simp only [Category.assoc]
      _ = (eqToHom (congrArg (fun F => F.obj x.fiber) (hscalar x.base r')) ≫
          ((M.scalar (e.functor.obj x.base) (θ.hom.app (op x.base) r')).map f.fiber ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj x.base) a).obj
            (((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj y.fiber)))
            (by rw [hr]; exact θnat f.base s)) ≫
          (M.scalarRestriction (e.functor.map f.base)
            (θ.hom.app (op y.base) s)).inv.app y.fiber)) ≫
          eqToHom (Eq.refl (((Q.map (e.functor.map f.base).op.toLoc).toFunctor).obj
            ((M.scalar (e.functor.obj y.base) (θ.hom.app (op y.base) s)).obj y.fiber))) := by
          simp only [eqToHom_refl, Category.comp_id]
  have hEqToHomReflect : ∀ (y : P.CoGrothendieck) {a a' : S.obj.obj (op y.base)}
      (h : a = a') (h' : θ.hom.app (op y.base) a = θ.hom.app (op y.base) a'),
      Ψ.map (eqToHom (congrArg
        (fun t => (⟨y.base, (L.scalar y.base t).obj y.fiber⟩ : P.CoGrothendieck)) h)) ≫
          (compAt y a').hom =
        (compAt y a).hom ≫ eqToHom (congrArg
          (fun t => (⟨e.functor.obj y.base,
            (M.scalar (e.functor.obj y.base) t).obj y.fiber⟩ : Q.CoGrothendieck)) h') := by
    intro y a a' h h'
    cases h
    simp [eqToHom_eqQ _ (Eq.refl _)]
  have ιmap_eqToHom : ∀ {b : D} {u v : Q.obj ⟨op b⟩} (h : u = v),
      (Pseudofunctor.CoGrothendieck.ι Q b).map (eqToHom h) =
        eqToHom (congrArg (fun z => (⟨b, z⟩ : Q.CoGrothendieck)) h) := by
    intro b u v h
    cases h
    simp only [eqToHom_refl]
    exact (Pseudofunctor.CoGrothendieck.ι Q b).map_id u
  have hdBase : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
      (Ψ.map (d w t).hom).base = (d' w t).hom.base := by
    intro w t
    have h := congrArg Pseudofunctor.CoGrothendieck.Hom.base (hdMap w t)
    simp only [CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      compAt_base] at h
    exact (Category.comp_id _).symm.trans h
  have hd0Base : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      (Ψ.map (d0 w).hom).base = (d0' w).hom.base := by
    intro w
    have h := congrArg Pseudofunctor.CoGrothendieck.Hom.base (hd0Map w)
    simp only [CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      unitAt_base] at h
    exact (Category.comp_id _).symm.trans h
  refine ⟨d, d0, δ, ?_, ?_, ?_, ?_, ?_⟩
  · intro w t
    apply e.functor.map_injective
    simp only [Functor.map_comp]
    rw [← Ψmap_base, hdBase]
    exact hb1 w t
  · intro w
    apply e.functor.map_injective
    simp only [Functor.map_comp]
    rw [← Ψmap_base, hd0Base]
    exact hb2 w
  · have ρRapp_inv : ∀ c : C, (ρRapp c).inv =
        eqToHom (hMunit.obj (e.functor.obj c)) ≫
          (unitAt ⟨c, @MonoidalCategoryStruct.tensorUnit _ _
            (L.monoidal c).toMonoidalCategoryStruct⟩).inv ≫
          eqToHom (congrArg Ψ.obj (hLunit.obj c)).symm := by
      intro c
      show ((eqToIso (congrArg Ψ.obj (hLunit.obj c)) ≪≫
        unitAt ⟨c, @MonoidalCategoryStruct.tensorUnit _ _
          (L.monoidal c).toMonoidalCategoryStruct⟩ ≪≫
        (eqToIso (hMunit.obj (e.functor.obj c))).symm).inv =
        eqToHom (hMunit.obj (e.functor.obj c)) ≫
          (unitAt ⟨c, @MonoidalCategoryStruct.tensorUnit _ _
            (L.monoidal c).toMonoidalCategoryStruct⟩).inv ≫
          eqToHom (congrArg Ψ.obj (hLunit.obj c)).symm)
      simp [Category.assoc]
    have srcEq : ∀ w : W.toSchPseudofunctor.CoGrothendieck, (d0' w).hom =
        δ'.hom.app ((map ρ).obj w) ≫ R'.map (e.functor.mapIso (b w)).inv ≫
          eqToHom (hMunit.obj (e.functor.obj (V.obj w).base)) := by
      intro w
      have h := heq_eqQ rfl (hMunit.obj (e.functor.obj (V.obj w).base)).symm (heq' w)
      simp only [eqToHom_refl, Category.id_comp, Category.assoc] at h
      exact h
    have goalEq : ∀ w : W.toSchPseudofunctor.CoGrothendieck, (d0 w).hom =
        (δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv) ≫
          eqToHom (hLunit.obj (V.obj w).base) := by
      intro w
      apply Ψ.map_injective
      apply (cancel_mono (unitAt (V.obj w)).hom).mp
      have hρ := ρRnat (b w).inv
      have hρ2 : Ψ.map (R.map (b w).inv) =
          (ρRapp ((map u ⋙ E).obj ((map ρ).obj w))).hom ≫
            R'.map (e.functor.map (b w).inv) ≫ (ρRapp (V.obj w).base).inv := by
        calc Ψ.map (R.map (b w).inv)
            = (Ψ.map (R.map (b w).inv) ≫ (ρRapp (V.obj w).base).hom) ≫
              (ρRapp (V.obj w).base).inv := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = ((ρRapp ((map u ⋙ E).obj ((map ρ).obj w))).hom ≫
              R'.map (e.functor.map (b w).inv)) ≫ (ρRapp (V.obj w).base).inv := by
              rw [hρ]
              rfl
          _ = (ρRapp ((map u ⋙ E).obj ((map ρ).obj w))).hom ≫
              R'.map (e.functor.map (b w).inv) ≫ (ρRapp (V.obj w).base).inv :=
              Category.assoc _ _ _
      calc Ψ.map (d0 w).hom ≫ (unitAt (V.obj w)).hom = (d0' w).hom := hd0Map w
        _ = δ'.hom.app ((map ρ).obj w) ≫ R'.map (e.functor.mapIso (b w)).inv ≫
            eqToHom (hMunit.obj (e.functor.obj (V.obj w).base)) := srcEq w
        _ = Ψ.map ((δ.hom.app ((map ρ).obj w) ≫ R.map (b w).inv) ≫
            eqToHom (hLunit.obj (V.obj w).base)) ≫ (unitAt (V.obj w)).hom := by
            have hδhom : ∀ z : Y.toSchPseudofunctor.CoGrothendieck,
                δ.hom.app z = (δapp z).hom := fun z => rfl
            rw [Functor.map_comp, Functor.map_comp, hδhom, hδapp_map, map_eqToHomΨ, hρ2,
              ρRapp_inv (V.obj w).base,
              Category.assoc ((δ'.app ((map ρ).obj w)).hom) ((ρRapp ((map u ⋙ E).obj ((map ρ).obj w))).inv) _,
              ← Category.assoc ((ρRapp _).inv) ((ρRapp _).hom) _, Iso.inv_hom_id,
              Category.id_comp]
            simp only [Category.assoc]
            rw [← Category.assoc (eqToHom (congrArg Ψ.obj (hLunit.obj (V.obj w).base)).symm)
                (eqToHom (congrArg Ψ.obj (hLunit.obj (V.obj w).base)))
                ((unitAt (V.obj w)).hom), eqToHom_trans, eqToHom_eqQ _ (Eq.refl _),
              eqToHom_refl, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
            simp [Functor.mapIso_inv]
    intro w
    rw [goalEq w]
    exact heq_of_eqToHom_compP _ _
  · rw [normalGlobalScalarCoherence_iff]
    have hcohM := (normalGlobalScalarCoherence_iff B M (V ⋙ Ψ)
      (fun w t => θ.hom.app (op (V.obj w).base) (r w t)) d' d0').mp hcoh'
    refine ⟨?_, ?_⟩
    · intro w
      obtain ⟨h0', hz'⟩ := hcohM.1 w
      have h0 : r w 0 = 0 := by
        calc r w 0 = θ.inv.app (op (V.obj w).base)
              (θ.hom.app (op (V.obj w).base) (r w 0)) := (θinv_θ _ _).symm
          _ = θ.inv.app (op (V.obj w).base) 0 := by rw [h0']
          _ = 0 := map_zero _
      have hzero : (L.scalarZero (V.obj w).base).hom.app (V.obj w).fiber ≫
          eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj (V.obj w).base)⟩) =>
            @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct)
            (hmono (V.obj w).base)) =
          eqToHom (congrArg (fun F => F.obj (V.obj w).fiber)
            (hscalar (V.obj w).base 0)) ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj (V.obj w).base) a).obj
            (V.obj w).fiber)) (map_zero (θ.hom.app (op (V.obj w).base)).hom)) ≫
          (M.scalarZero (e.functor.obj (V.obj w).base)).hom.app (V.obj w).fiber := by
        rw [hZeroC (V.obj w).base (V.obj w).fiber hscalar hmono]
        simp only [Category.assoc]
        have hcancelLast : eqToHom (congrArg (fun M =>
            (@MonoidalCategoryStruct.tensorUnit _ _
              (@Monoidal.functorCategoryMonoidalStruct _ _ _ _ M)).obj (V.obj w).fiber)
            (hmono (V.obj w).base).symm) ≫
            eqToHom (congrArg (fun I : MonoidalCategory (Q.obj ⟨op (e.functor.obj (V.obj w).base)⟩) =>
              @MonoidalCategoryStruct.tensorUnit _ _ I.toMonoidalCategoryStruct)
              (hmono (V.obj w).base)) = 𝟙 _ :=
          (eqToHom_trans _ _).trans (eqToHom_eqFiberQ _ (Eq.refl _))
        simp [hcancelLast]
      have hι : (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj w).base)).map
            ((L.scalarZero (V.obj w).base).hom.app (V.obj w).fiber) ≫
          (unitAt (V.obj w)).hom =
          (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj w).base)).map
            (eqToHom (congrArg (fun F => F.obj (V.obj w).fiber)
              (hscalar (V.obj w).base 0)) ≫
            eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj (V.obj w).base) a).obj
              (V.obj w).fiber)) (map_zero (θ.hom.app (op (V.obj w).base)).hom)) ≫
            (M.scalarZero (e.functor.obj (V.obj w).base)).hom.app (V.obj w).fiber) := by
        rw [unitAt_hom, ← Functor.map_comp, hzero]
      refine ⟨h0, ?_⟩
      apply Ψ.map_injective
      apply (cancel_mono (unitAt (V.obj w)).hom).mp
      calc Ψ.map ((d w 0).hom ≫ eqToHom (congrArg
              (fun a => (⟨(V.obj w).base, (L.scalar (V.obj w).base a).obj (V.obj w).fiber⟩ :
                P.CoGrothendieck)) h0) ≫
            (Pseudofunctor.CoGrothendieck.ι P (V.obj w).base).map
              ((L.scalarZero (V.obj w).base).hom.app (V.obj w).fiber)) ≫
            (unitAt (V.obj w)).hom
          = (d' w 0).hom ≫ eqToHom (congrArg
              (fun a => (⟨e.functor.obj (V.obj w).base,
                (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                Q.CoGrothendieck)) h0') ≫
            (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj w).base)).map
              ((M.scalarZero (e.functor.obj (V.obj w).base)).hom.app (V.obj w).fiber) := by
            rw [Functor.map_comp, Functor.map_comp]
            simp only [Category.assoc]
            rw [ιmapΨ, hι, Functor.map_comp, Functor.map_comp, ← compAt_hom, ιmap_eqToHom,
              ← Category.assoc (Ψ.map (eqToHom (congrArg
                (fun a => (⟨(V.obj w).base, (L.scalar (V.obj w).base a).obj (V.obj w).fiber⟩ :
                  P.CoGrothendieck)) h0))) ((compAt (V.obj w) 0).hom) _,
              hEqToHomReflect (V.obj w) h0 (h0'.trans (map_zero (θ.hom.app (op (V.obj w).base)).hom).symm),
              Category.assoc ((compAt (V.obj w) (r w 0)).hom)
                (eqToHom (congrArg
                  (fun a => (⟨e.functor.obj (V.obj w).base,
                    (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                    Q.CoGrothendieck)) (h0'.trans (map_zero (θ.hom.app (op (V.obj w).base)).hom).symm))) _,
              ← Category.assoc (Ψ.map (d w 0).hom) ((compAt (V.obj w) (r w 0)).hom) _, hdMap,
              ← Category.assoc
                (eqToHom (congrArg
                  (fun a => (⟨e.functor.obj (V.obj w).base,
                    (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                    Q.CoGrothendieck)) (h0'.trans (map_zero (θ.hom.app (op (V.obj w).base)).hom).symm)))
                (eqToHom (congrArg (fun z => (⟨e.functor.obj (V.obj w).base, z⟩ :
                  Q.CoGrothendieck)) (congrArg
                  (fun a => ((M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber))
                  (map_zero (θ.hom.app (op (V.obj w).base)).hom))))
                ((Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj w).base)).map
                  ((M.scalarZero (e.functor.obj (V.obj w).base)).hom.app (V.obj w).fiber)),
              eqToHom_trans,
              eqToHom_eqQ _ (congrArg
                (fun a => (⟨e.functor.obj (V.obj w).base,
                  (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                  Q.CoGrothendieck)) h0')]
        _ = (V ⋙ Ψ).map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor w.base).map
              ((B.zeroIso w.base).hom.app w.fiber)) ≫ (d0' w).hom := hz'
        _ = Ψ.map (V.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor w.base).map
              ((B.zeroIso w.base).hom.app w.fiber)) ≫ (d0 w).hom) ≫
            (unitAt (V.obj w)).hom := by
            rw [Functor.map_comp, Category.assoc, hd0Map]
            try rfl
    · intro z w f s s' eV
      obtain ⟨hRes', hrestr'⟩ := hcohM.2 f s
      have hRes : r z (f.base.appTop s) = S.obj.map (V.map f).base.op (r w s) := by
        calc r z (f.base.appTop s)
            = θ.inv.app (op (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z (f.base.appTop s))) :=
              (θinv_θ _ _).symm
          _ = θ.inv.app (op (V.obj z).base)
              (O.obj.map (e.functor.map (V.map f).base).op
                (θ.hom.app (op (V.obj w).base) (r w s))) :=
              congrArg _ hRes'
          _ = S.obj.map (V.map f).base.op
              (θ.inv.app (op (V.obj w).base)
                (θ.hom.app (op (V.obj w).base) (r w s))) :=
              θinv_nat (V.map f).base _
          _ = S.obj.map (V.map f).base.op (r w s) := by rw [θinv_θ]
      refine ⟨hRes, ?_⟩
      apply Ψ.map_injective
      apply (cancel_mono (compAt (V.obj w) (r w s)).hom).mp
      calc Ψ.map (V.map (normalActionScaledArrow B f s) ≫ (d w s).hom) ≫
            (compAt (V.obj w) (r w s)).hom
          = (V ⋙ Ψ).map (normalActionScaledArrow B f s) ≫ (d' w s).hom := by
            rw [Functor.map_comp, Category.assoc, hdMap]
            simp only [Functor.comp_map]
        _ = (d' z (f.base.appTop s)).hom ≫
            normalPicardScaledArrowFrom M ((V ⋙ Ψ).map f)
              (θ.hom.app (op (V.obj w).base) (r w s))
              (θ.hom.app (op (V.obj z).base) (r z (f.base.appTop s))) hRes' := hrestr'
        _ = Ψ.map ((d z (f.base.appTop s)).hom ≫
            normalPicardScaledArrowFrom L (V.map f) (r w s) (r z (f.base.appTop s)) hRes) ≫
            (compAt (V.obj w) (r w s)).hom := by
            rw [Functor.map_comp, Category.assoc,
              hScaledMap (V.map f) (r w s) (r z (f.base.appTop s)) hRes,
              ← Category.assoc (Ψ.map (d z (f.base.appTop s)).hom)
                ((compAt (V.obj z) (r z (f.base.appTop s))).hom) _, hdMap]
            simp only [Functor.comp_map]
  · rw [normalGlobalScalarUnitMulCoherence_iff]
    have hunitmulM := (normalGlobalScalarUnitMulCoherence_iff B M (V ⋙ Ψ)
      (fun w t => θ.hom.app (op (V.obj w).base) (r w t)) d').mp hunitmul'
    refine ⟨?_, ?_⟩
    · intro w
      obtain ⟨h1', hone'⟩ := hunitmulM.1 w
      have h1 : r w 1 = 1 := by
        calc r w 1 = θ.inv.app (op (V.obj w).base)
              (θ.hom.app (op (V.obj w).base) (r w 1)) := (θinv_θ _ _).symm
          _ = θ.inv.app (op (V.obj w).base) 1 := by rw [h1']
          _ = 1 := map_one _
      refine ⟨h1, ?_⟩
      apply Ψ.map_injective
      calc Ψ.map (V.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor w.base).map
              ((B.unitIso w.base).hom.app w.fiber)) ≫ (d w 1).hom ≫
            eqToHom (congrArg
              (fun a => (⟨(V.obj w).base, (L.scalar (V.obj w).base a).obj (V.obj w).fiber⟩ :
                P.CoGrothendieck)) h1) ≫
            (Pseudofunctor.CoGrothendieck.ι P (V.obj w).base).map
              ((L.scalarOne (V.obj w).base).hom.app (V.obj w).fiber))
          = (V ⋙ Ψ).map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor w.base).map
              ((B.unitIso w.base).hom.app w.fiber)) ≫ (d' w 1).hom ≫
            eqToHom (congrArg
              (fun a => (⟨e.functor.obj (V.obj w).base,
                (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                Q.CoGrothendieck)) h1') ≫
            (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj w).base)).map
              ((M.scalarOne (e.functor.obj (V.obj w).base)).hom.app (V.obj w).fiber) := by
            have hone : (L.scalarOne (V.obj w).base).hom.app (V.obj w).fiber =
                eqToHom (congrArg (fun F => F.obj (V.obj w).fiber)
                  (hscalar (V.obj w).base 1)) ≫
                eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj (V.obj w).base) a).obj
                  (V.obj w).fiber)) (map_one (θ.hom.app (op (V.obj w).base)).hom)) ≫
                (M.scalarOne (e.functor.obj (V.obj w).base)).hom.app (V.obj w).fiber :=
              hOneC (V.obj w).base (V.obj w).fiber hscalar
            rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ιmapΨ, hone,
              Functor.map_comp, Functor.map_comp]
            simp only [Category.assoc]
            rw [← compAt_hom, ιmap_eqToHom,
              ← Category.assoc (Ψ.map (eqToHom (congrArg
                (fun a => (⟨(V.obj w).base, (L.scalar (V.obj w).base a).obj (V.obj w).fiber⟩ :
                  P.CoGrothendieck)) h1))) ((compAt (V.obj w) 1).hom) _,
              hEqToHomReflect (V.obj w) h1
                (h1'.trans (map_one (θ.hom.app (op (V.obj w).base)).hom).symm),
              Category.assoc ((compAt (V.obj w) (r w 1)).hom)
                (eqToHom (congrArg
                  (fun a => (⟨e.functor.obj (V.obj w).base,
                    (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                    Q.CoGrothendieck)) (h1'.trans (map_one (θ.hom.app (op (V.obj w).base)).hom).symm))) _,
              ← Category.assoc (Ψ.map (d w 1).hom) ((compAt (V.obj w) (r w 1)).hom) _, hdMap,
              ← Category.assoc
                (eqToHom (congrArg
                  (fun a => (⟨e.functor.obj (V.obj w).base,
                    (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                    Q.CoGrothendieck)) (h1'.trans (map_one (θ.hom.app (op (V.obj w).base)).hom).symm)))
                (eqToHom (congrArg (fun z => (⟨e.functor.obj (V.obj w).base, z⟩ :
                  Q.CoGrothendieck)) (congrArg
                  (fun a => ((M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber))
                  (map_one (θ.hom.app (op (V.obj w).base)).hom))))
                ((Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj w).base)).map
                  ((M.scalarOne (e.functor.obj (V.obj w).base)).hom.app (V.obj w).fiber)),
              eqToHom_trans,
              eqToHom_eqQ _ (congrArg
                (fun a => (⟨e.functor.obj (V.obj w).base,
                  (M.scalar (e.functor.obj (V.obj w).base) a).obj (V.obj w).fiber⟩ :
                  Q.CoGrothendieck)) h1')]
            try simp only [Functor.comp_map]
        _ = 𝟙 ((V ⋙ Ψ).obj w) := hone'
        _ = Ψ.map (𝟙 (V.obj w)) := by
            rw [CategoryTheory.Functor.map_id]
            try rfl
    · intro z s t y zt IN IP scaled
      obtain ⟨hm', hRes', hmul'⟩ := hunitmulM.2 z s t
      have hm : r z (s * t) = r z s * r z t := by
        calc r z (s * t) = θ.inv.app (op (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z (s * t))) := (θinv_θ _ _).symm
          _ = θ.inv.app (op (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z s) *
                θ.hom.app (op (V.obj z).base) (r z t)) := by rw [hm']
          _ = θ.inv.app (op (V.obj z).base) (θ.hom.app (op (V.obj z).base) (r z s)) *
              θ.inv.app (op (V.obj z).base) (θ.hom.app (op (V.obj z).base) (r z t)) :=
              (map_mul (θ.inv.app (op (V.obj z).base)).hom _ _)
          _ = r z s * r z t := by rw [θinv_θ, θinv_θ]
      have hRes : r zt s = S.obj.map (d z t).hom.base.op (r z s) := by
        calc r zt s = θ.inv.app (op (V.obj zt).base)
              (θ.hom.app (op (V.obj zt).base) (r zt s)) := (θinv_θ _ _).symm
          _ = θ.inv.app (op (V.obj zt).base)
              (O.obj.map (e.functor.map (d z t).hom.base).op
                (θ.hom.app (op (V.obj z).base) (r z s))) := by
              rw [hRes', ← hdBase, Ψmap_base]
              rfl
          _ = S.obj.map (d z t).hom.base.op
              (θ.inv.app (op (V.obj z).base)
                (θ.hom.app (op (V.obj z).base) (r z s))) :=
              θinv_nat (d z t).hom.base _
          _ = S.obj.map (d z t).hom.base.op (r z s) := by rw [θinv_θ]
      refine ⟨hm, hRes, ?_⟩
      let comp2 : Ψ.obj ⟨(V.obj z).base,
          ((L.scalar (V.obj z).base (r z s)).obj
            ((L.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber))⟩ ≅
          ⟨e.functor.obj (V.obj z).base,
            ((M.scalar (e.functor.obj (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z s))).obj
              ((M.scalar (e.functor.obj (V.obj z).base)
                (θ.hom.app (op (V.obj z).base) (r z t))).obj (V.obj z).fiber))⟩ :=
        compAt ⟨(V.obj z).base, ((L.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber)⟩
            (r z s) ≪≫
          (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).mapIso
            ((M.scalar (e.functor.obj (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z s))).mapIso
              (eqToIso (congrArg (fun F => F.obj (V.obj z).fiber)
                (hscalar (V.obj z).base (r z t)))))
      have hcomp2_hom : comp2.hom =
          (compAt ⟨(V.obj z).base, ((L.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber)⟩
            (r z s)).hom ≫
          (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
            ((M.scalar (e.functor.obj (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z s))).map
              (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
                (hscalar (V.obj z).base (r z t))))) :=
        rfl
      have hmulC : (L.scalarMul (V.obj z).base (r z s) (r z t)).hom.app (V.obj z).fiber ≫
          eqToHom (congrArg (fun F =>
            F.obj ((L.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber))
            (hscalar (V.obj z).base (r z s))) ≫
          ((M.scalar (e.functor.obj (V.obj z).base)
            (θ.hom.app (op (V.obj z).base) (r z s))).map
            (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
              (hscalar (V.obj z).base (r z t))))) =
          eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
            (hscalar (V.obj z).base (r z s * r z t))) ≫
          eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj (V.obj z).base) a).obj
            (V.obj z).fiber)) (map_mul (θ.hom.app (op (V.obj z).base)).hom (r z s) (r z t))) ≫
          (M.scalarMul (e.functor.obj (V.obj z).base)
            (θ.hom.app (op (V.obj z).base) (r z s))
            (θ.hom.app (op (V.obj z).base) (r z t))).hom.app (V.obj z).fiber := by
        rw [hMulC (V.obj z).base (r z s) (r z t) (V.obj z).fiber hscalar]
        simp only [Category.assoc, map_eqToHomFiberQ, eqToHom_trans]
        rw [eqToHom_eqFiberQ _ (Eq.refl _), eqToHom_refl, Category.comp_id]
      have hι2 : (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
            ((L.scalarMul (V.obj z).base (r z s) (r z t)).hom.app (V.obj z).fiber) ≫
          (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
            (eqToHom (congrArg (fun F =>
              F.obj ((L.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber))
              (hscalar (V.obj z).base (r z s)))) ≫
          (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
            ((M.scalar (e.functor.obj (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z s))).map
              (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
                (hscalar (V.obj z).base (r z t))))) =
          (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
            (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
              (hscalar (V.obj z).base (r z s * r z t))) ≫
            eqToHom (congrArg (fun a => ((M.scalar (e.functor.obj (V.obj z).base) a).obj
              (V.obj z).fiber)) (map_mul (θ.hom.app (op (V.obj z).base)).hom (r z s) (r z t))) ≫
            (M.scalarMul (e.functor.obj (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z s))
              (θ.hom.app (op (V.obj z).base) (r z t))).hom.app (V.obj z).fiber) := by
        rw [← Functor.map_comp, ← Functor.map_comp, hmulC]
      have hdEq : Ψ.map (d z t).hom =
          (d' z t).hom ≫ (compAt (V.obj z) (r z t)).inv := by
        calc Ψ.map (d z t).hom
            = (Ψ.map (d z t).hom ≫ (compAt (V.obj z) (r z t)).hom) ≫
              (compAt (V.obj z) (r z t)).inv := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = (d' z t).hom ≫ (compAt (V.obj z) (r z t)).inv := by rw [hdMap]
      have hg : θ.hom.app (op (V.obj z).base) (r z s) =
          O.obj.map (compAt (V.obj z) (r z t)).inv.base.op
            (θ.hom.app (op (V.obj z).base) (r z s)) := by
        rw [compAt_inv_base]
        exact (O.obj.map_id_apply _ _).symm
      have hrOproof : θ.hom.app (op (V.obj zt).base) (r zt s) =
          O.obj.map (Ψ.map (d z t).hom).base.op
            (θ.hom.app (op (V.obj z).base) (r z s)) := by
        rw [hRes]
        exact θnat (d z t).hom.base (r z s)
      have hcomp : normalPicardScaledArrowFrom M (Ψ.map (d z t).hom)
            (θ.hom.app (op (V.obj z).base) (r z s))
            (θ.hom.app (op (V.obj zt).base) (r zt s)) hrOproof =
          normalPicardScaledArrowFrom M (d' z t).hom
            (θ.hom.app (op (V.obj z).base) (r z s))
            (θ.hom.app (op (V.obj zt).base) (r zt s)) hRes' ≫
          normalPicardScaledArrowFrom M (compAt (V.obj z) (r z t)).inv
            (θ.hom.app (op (V.obj z).base) (r z s))
            (θ.hom.app (op (V.obj z).base) (r z s)) hg := by
        have hrOproof' : θ.hom.app (op (V.obj zt).base) (r zt s) =
            O.obj.map ((d' z t).hom ≫ (compAt (V.obj z) (r z t)).inv).base.op
              (θ.hom.app (op (V.obj z).base) (r z s)) := by
          rw [← hdEq]
          exact hrOproof
        have hcong : normalPicardScaledArrowFrom M (Ψ.map (d z t).hom)
              (θ.hom.app (op (V.obj z).base) (r z s))
              (θ.hom.app (op (V.obj zt).base) (r zt s)) hrOproof =
            normalPicardScaledArrowFrom M ((d' z t).hom ≫ (compAt (V.obj z) (r z t)).inv)
              (θ.hom.app (op (V.obj z).base) (r z s))
              (θ.hom.app (op (V.obj zt).base) (r zt s)) hrOproof' := by
          revert hrOproof
          generalize hφ : Ψ.map (d z t).hom = φ
          intro hrOproof
          have hφ2 : φ = (d' z t).hom ≫ (compAt (V.obj z) (r z t)).inv :=
            hφ.symm.trans hdEq
          subst hφ2
          rfl
        rw [hcong]
        exact normalPicardScaledArrowFrom_comp M (d' z t).hom
          (compAt (V.obj z) (r z t)).inv
          (θ.hom.app (op (V.obj z).base) (r z s))
          (θ.hom.app (op (V.obj z).base) (r z s))
          (θ.hom.app (op (V.obj zt).base) (r zt s)) hg hRes' hrOproof'
      have hcancel2 : normalPicardScaledArrowFrom M (compAt (V.obj z) (r z t)).inv
            (θ.hom.app (op (V.obj z).base) (r z s))
            (θ.hom.app (op (V.obj z).base) (r z s)) hg ≫
          (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
            ((M.scalar (e.functor.obj (V.obj z).base)
              (θ.hom.app (op (V.obj z).base) (r z s))).map
              (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
                (hscalar (V.obj z).base (r z t))))) = 𝟙 _ := by
        have hg' : θ.hom.app (op (V.obj z).base) (r z s) =
            O.obj.map (𝟙 (e.functor.obj (V.obj z).base)).op
              (θ.hom.app (op (V.obj z).base) (r z s)) :=
          (O.obj.map_id_apply _ _).symm
        have hstep : normalPicardScaledArrowFrom M (compAt (V.obj z) (r z t)).inv
              (θ.hom.app (op (V.obj z).base) (r z s))
              (θ.hom.app (op (V.obj z).base) (r z s)) hg =
            (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
              ((M.scalar (e.functor.obj (V.obj z).base)
                (θ.hom.app (op (V.obj z).base) (r z s))).map
                (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
                  (hscalar (V.obj z).base (r z t)).symm))) :=
          normalPicardScaledArrowFrom_ι_map M _ _ hg'
        rw [hstep, ← Functor.map_comp, ← Functor.map_comp, eqToHom_trans,
          eqToHom_eqFiberQ _ (Eq.refl _), eqToHom_refl, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id]
        try rfl
      apply Ψ.map_injective
      apply (cancel_mono comp2.hom).mp
      calc Ψ.map ((d z (s * t)).hom ≫ eqToHom (congrArg scaled
              (show r z (s * t) = r z s * r z t from hm)) ≫
            (Pseudofunctor.CoGrothendieck.ι P (V.obj z).base).map
              ((L.scalarMul (V.obj z).base (r z s) (r z t)).hom.app (V.obj z).fiber)) ≫
            comp2.hom
          = (d' z (s * t)).hom ≫ eqToHom (congrArg
              (fun a => (⟨e.functor.obj (V.obj z).base,
                (M.scalar (e.functor.obj (V.obj z).base) a).obj (V.obj z).fiber⟩ :
                Q.CoGrothendieck)) hm') ≫
            (Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
              ((M.scalarMul (e.functor.obj (V.obj z).base)
                (θ.hom.app (op (V.obj z).base) (r z s))
                (θ.hom.app (op (V.obj z).base) (r z t))).hom.app (V.obj z).fiber) := by
            rw [Functor.map_comp, Functor.map_comp, ιmapΨ, hcomp2_hom]
            simp only [Category.assoc]
            rw [← Category.assoc
                ((Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
                  ((L.scalarMul (V.obj z).base (r z s) (r z t)).hom.app (V.obj z).fiber))
                ((compAt ⟨(V.obj z).base,
                  ((L.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber)⟩ (r z s)).hom)
                ((Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
                  ((M.scalar (e.functor.obj (V.obj z).base)
                    (θ.hom.app (op (V.obj z).base) (r z s))).map
                    (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
                      (hscalar (V.obj z).base (r z t)))))), compAt_hom]
            simp only [Category.assoc]
            rw [hι2, Functor.map_comp, Functor.map_comp, ← compAt_hom, ιmap_eqToHom,
              ← Category.assoc (Ψ.map (eqToHom (congrArg scaled hm)))
                ((compAt (V.obj z) (r z s * r z t)).hom) _,
              hEqToHomReflect (V.obj z) hm
                (hm'.trans (map_mul (θ.hom.app (op (V.obj z).base)).hom (r z s) (r z t)).symm),
              Category.assoc ((compAt (V.obj z) (r z (s * t))).hom)
                (eqToHom (congrArg
                  (fun a => (⟨e.functor.obj (V.obj z).base,
                    (M.scalar (e.functor.obj (V.obj z).base) a).obj (V.obj z).fiber⟩ :
                    Q.CoGrothendieck))
                  (hm'.trans (map_mul (θ.hom.app (op (V.obj z).base)).hom (r z s) (r z t)).symm))) _,
              ← Category.assoc (Ψ.map (d z (s * t)).hom)
                ((compAt (V.obj z) (r z (s * t))).hom) _, hdMap,
              ← Category.assoc
                (eqToHom (congrArg
                  (fun a => (⟨e.functor.obj (V.obj z).base,
                    (M.scalar (e.functor.obj (V.obj z).base) a).obj (V.obj z).fiber⟩ :
                    Q.CoGrothendieck))
                  (hm'.trans (map_mul (θ.hom.app (op (V.obj z).base)).hom (r z s) (r z t)).symm)))
                _
                ((Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
                  ((M.scalarMul (e.functor.obj (V.obj z).base)
                    (θ.hom.app (op (V.obj z).base) (r z s))
                    (θ.hom.app (op (V.obj z).base) (r z t))).hom.app (V.obj z).fiber)),
              eqToHom_trans,
              eqToHom_eqQ _ (congrArg
                (fun a => (⟨e.functor.obj (V.obj z).base,
                  (M.scalar (e.functor.obj (V.obj z).base) a).obj (V.obj z).fiber⟩ :
                  Q.CoGrothendieck)) hm')]
        _ = (V ⋙ Ψ).map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
              ((B.assocIso z.base s t).hom.app z.fiber)) ≫ (d' zt s).hom ≫
            normalPicardScaledArrowFrom M (d' z t).hom
              (θ.hom.app (op (V.obj z).base) (r z s))
              (θ.hom.app (op (V.obj zt).base) (r zt s)) hRes' := hmul'
        _ = Ψ.map (V.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
              ((B.assocIso z.base s t).hom.app z.fiber)) ≫ (d zt s).hom ≫
            normalPicardScaledArrowFrom L (d z t).hom (r z s) (r zt s) hRes) ≫
            comp2.hom := by
            rw [Functor.map_comp, Functor.map_comp, hcomp2_hom, Category.assoc,
              Category.assoc (Ψ.map (d zt s).hom)
                (Ψ.map (normalPicardScaledArrowFrom L (d z t).hom (r z s) (r zt s) hRes)) _,
              ← Category.assoc
                (Ψ.map (normalPicardScaledArrowFrom L (d z t).hom (r z s) (r zt s) hRes))
                ((compAt ⟨(V.obj z).base,
                  ((L.scalar (V.obj z).base (r z t)).obj (V.obj z).fiber)⟩ (r z s)).hom)
                ((Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
                  ((M.scalar (e.functor.obj (V.obj z).base)
                    (θ.hom.app (op (V.obj z).base) (r z s))).map
                    (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
                      (hscalar (V.obj z).base (r z t)))))),
              hScaledMap (d z t).hom (r z s) (r zt s) hRes,
              Category.assoc ((compAt (V.obj zt) (r zt s)).hom)
                (normalPicardScaledArrowFrom M (Ψ.map (d z t).hom)
                  (θ.hom.app (op (V.obj z).base) (r z s))
                  (θ.hom.app (op (V.obj zt).base) (r zt s)) hrOproof) _,
              ← Category.assoc (Ψ.map (d zt s).hom)
                ((compAt (V.obj zt) (r zt s)).hom) _, hdMap, hcomp,
              Category.assoc
                (normalPicardScaledArrowFrom M (d' z t).hom
                  (θ.hom.app (op (V.obj z).base) (r z s))
                  (θ.hom.app (op (V.obj zt).base) (r zt s)) hRes')
                (normalPicardScaledArrowFrom M (compAt (V.obj z) (r z t)).inv
                  (θ.hom.app (op (V.obj z).base) (r z s))
                  (θ.hom.app (op (V.obj z).base) (r z s)) hg)
                ((Pseudofunctor.CoGrothendieck.ι Q (e.functor.obj (V.obj z).base)).map
                  ((M.scalar (e.functor.obj (V.obj z).base)
                    (θ.hom.app (op (V.obj z).base) (r z s))).map
                    (eqToHom (congrArg (fun F => F.obj (V.obj z).fiber)
                      (hscalar (V.obj z).base (r z t)))))),
              hcancel2]
            exact congrArg (fun φ => Ψ.map (V.map
                ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
                  ((B.assocIso z.base s t).hom.app z.fiber))) ≫ (d' zt s).hom ≫ φ)
              (Category.comp_id _).symm


end CotangentLocal
end HodgeAtoms.Stack
