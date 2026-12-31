module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.idealPullbackSheafHom_comp

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)

/-- Geometric part of the flat cartesian comparison of normal cones: the conormal
comparison is an isomorphism and the normal cone of `i'` is the pullback of that of `i`
along `g`, via `normalConeToPullback` followed by the first pullback projection. -/
private theorem normalConeFlatCartesianGeometry
    {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) :
    let C := (Over.mk i.normalConeToBase)
    let C' := (Over.mk i'.normalConeToBase)
    IsIso (conormalCartesianMap sq) ∧
    ∃ q : (Over.map g).obj C' ⟶ C,
      q.left = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _ ∧
      IsPullback q.left C'.hom C.hom g := by
  have h1 : IsIso ((Scheme.Modules.pullback g).map i.conormalObjIsoPullbackKer.hom) :=
    ((Scheme.Modules.pullback g).mapIso i.conormalObjIsoPullbackKer).isIso_hom
  have h2 : IsIso ((Scheme.Modules.pullbackComp g i).hom.app i.ker.sheaf) :=
    NatIso.hom_app_isIso _ _
  have h3 : IsIso ((Scheme.Modules.pullbackCongr sq.w.symm).hom.app i.ker.sheaf) :=
    NatIso.hom_app_isIso _ _
  have h4 : IsIso ((Scheme.Modules.pullbackComp i' r).inv.app i.ker.sheaf) :=
    NatIso.inv_app_isIso _ _
  have h5 : IsIso ((Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom r ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm))) :=
    ((Scheme.Modules.pullback i').mapIso (asIso (i.ker.pullbackSheafHom r ≫
      eqToHom (congrArg Scheme.IdealSheafData.sheaf
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm)))).isIso_hom
  have h6 : IsIso (i'.conormalObjIsoPullbackKer.inv) := Iso.isIso_inv _
  have hiso : IsIso (conormalCartesianMap sq) := by
    unfold conormalCartesianMap
    exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 (IsIso.comp_isIso' h3
      (IsIso.comp_isIso' h4 (IsIso.comp_isIso' h5 h6))))
  have hw : (Scheme.Hom.normalConeToPullback sq ≫
        pullback.fst i.normalConeToBase g) ≫ i.normalConeToBase =
      i'.normalConeToBase ≫ g := by
    calc (Scheme.Hom.normalConeToPullback sq ≫
          pullback.fst i.normalConeToBase g) ≫ i.normalConeToBase
        = Scheme.Hom.normalConeToPullback sq ≫
          (pullback.fst i.normalConeToBase g ≫ i.normalConeToBase) :=
        Category.assoc _ _ _
      _ = Scheme.Hom.normalConeToPullback sq ≫
          (pullback.snd i.normalConeToBase g ≫ g) := by
        rw [pullback.condition]
      _ = (Scheme.Hom.normalConeToPullback sq ≫
          pullback.snd i.normalConeToBase g) ≫ g :=
        (Category.assoc _ _ _).symm
      _ = i'.normalConeToBase ≫ g := by
        rw [Scheme.Hom.normalConeToPullback_snd]
  have hpb : IsPullback (pullback.fst i.normalConeToBase g)
      (pullback.snd i.normalConeToBase g) i.normalConeToBase g :=
    IsPullback.of_isLimit (c := PullbackCone.mk (pullback.fst i.normalConeToBase g)
      (pullback.snd i.normalConeToBase g) pullback.condition) (pullbackIsPullback _ _)
  have hgeom : IsPullback (Scheme.Hom.normalConeToPullback sq ≫
        pullback.fst i.normalConeToBase g) i'.normalConeToBase
      i.normalConeToBase g := by
    apply hpb.of_iso (asIso (Scheme.Hom.normalConeToPullback sq)).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simp
    · have hsnd := Scheme.Hom.normalConeToPullback_snd sq
      rw [← hsnd]
      simp
    · simp
    · simp
  exact ⟨hiso, Over.homMk _ hw, rfl, hgeom⟩

/-- Degree-one part of the Rees algebra comparison for one pullback square of a closed
immersion: the underlying module map is the pullback composition identification, the transport
along the square, the inverse pullback composition identification, and the pullback of the ideal
pullback map `(j.ker ^ 1).pullbackSheafHom fU`. (Statement from 76b70ccc378b, opencode-1215-x2ii;
proved here by comparing the factors up to `HEq`.) -/
private theorem reesCartesianDegreeOne
    {X X' U U' : Scheme.{u}}
    {j : X ⟶ U} {j' : X' ⟶ U'} {g : X' ⟶ X} {fU : U' ⟶ U}
    [IsClosedImmersion j]
    (h : IsPullback j' g fU j) :
    (((GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app
        ((GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra)) ≫
      GradedQuasicoherentAlgebra.degreeOne.map
        (Scheme.Hom.reesAlgebraPullbackHomOfIsPullback h)).hom =
    eqToHom (by
        simp only [Functor.comp_obj, QuasicoherentSheaf.pullback_obj_obj,
          GradedQuasicoherentAlgebra.degree_obj_obj,
          GradedQuasicoherentAlgebra.pullback_obj_obj_X,
          congrFun j.ker.reesAlgebra_obj_X 1]) ≫
      ((Scheme.Modules.pullbackComp g j).hom.app (j.ker ^ 1).sheaf ≫
        (Scheme.Modules.pullbackCongr h.w.symm).hom.app (j.ker ^ 1).sheaf ≫
        (Scheme.Modules.pullbackComp j' fU).inv.app (j.ker ^ 1).sheaf ≫
        (Scheme.Modules.pullback j').map
          ((j.ker ^ 1).pullbackSheafHom fU ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              ((Scheme.IdealSheafData.comap_pow j.ker fU 1).trans
                (congrArg (· ^ 1) (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j h).symm))))) ≫
      eqToHom (by
        simp only [GradedQuasicoherentAlgebra.degree_obj_obj,
          GradedQuasicoherentAlgebra.pullback_obj_obj_X,
          congrFun j'.ker.reesAlgebra_obj_X 1]) := by
  have hR : j.ker.reesAlgebra.obj.X 1 = (j.ker ^ 1).sheaf := congrFun j.ker.reesAlgebra_obj_X 1
  have eqHom1 : ∀ {Y : Scheme.{u}} {A B : GradedQuasicoherentAlgebra Y} (e : A = B),
      (eqToHom e).hom.hom.hom 1 =
        eqToHom (congrFun (congrArg (fun C => C.obj.X) e) 1) := by
    intro Y A B e
    cases e
    rfl
  have eqToHom_heq : ∀ {C : Type _} [Category C] {A B A' B' : C} (p : A = B) (p' : A' = B'),
      A = A' → eqToHom p ≍ eqToHom p' := by
    intro C _ A B A' B' p p' hA
    subst hA p p'
    rfl
  have map_heq : ∀ {Y Z : Scheme.{u}} (F : Y.Modules ⥤ Z.Modules) {A B A' B' : Y.Modules}
      {f : A ⟶ B} {f' : A' ⟶ B'}, A = A' → B = B' → f ≍ f' → F.map f ≍ F.map f' := by
    intro Y Z F A B A' B' f f' hA hB hf
    subst hA hB
    cases hf
    rfl
  refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_hom,
    GradedQuasicoherentAlgebra.degree_map_hom,
    Scheme.Hom.reesAlgebraPullbackHomOfIsPullback_def, CommMon.comp_hom,
    GradedObject.categoryOfGradedObjects_comp]
  refine (eqToHom_comp_heq_iff _ _ _).2 ((eqToHom_comp_heq_iff _ _ _).2
    ((comp_eqToHom_heq_iff _ _ _).2 ?_))
  refine heq_comp ?_ ?_ ?_ ?h1 (heq_comp ?_ ?_ ?_ ?h2 (heq_comp ?_ ?_ ?_ ?h3 ?h4))
  case h1 =>
    simp only [GradedQuasicoherentAlgebra.pullbackComp_hom_app_hom_hom_hom]
    refine (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 ?_)
    exact congr_arg_heq (fun M => (Scheme.Modules.pullbackComp g j).hom.app M) hR
  case h2 =>
    simp only [eqHom1, Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
    exact eqToHom_heq _ _ (by
      simp only [GradedQuasicoherentAlgebra.pullback_obj_obj_X, hR])
  case h3 =>
    simp only [GradedQuasicoherentAlgebra.pullbackComp_inv_app_hom_hom_hom]
    refine (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 ?_)
    exact congr_arg_heq (fun M => (Scheme.Modules.pullbackComp j' fU).inv.app M) hR
  case h4 =>
    simp only [eqHom1]
    refine (comp_eqToHom_heq_iff _ _ _).2 ?_
    simp only [GradedQuasicoherentAlgebra.pullback_map_hom_hom_hom]
    refine (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 ?_)
    refine map_heq _ ?_ ?_ ?_
    · exact (GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _).trans (congrArg _ hR)
    · exact (congrFun (Scheme.IdealSheafData.reesAlgebra_obj_X _) 1).trans (by
        rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback j h])
    · simp only [Scheme.IdealSheafData.reesAlgebraPullbackHom_hom_hom_hom,
        Scheme.IdealSheafData.reesPullbackComponent_def]
      refine (eqToHom_comp_heq_iff _ _ _).2 ?_
      refine (heq_comp_eqToHom_iff _ _ _).2 ?_
      exact (comp_eqToHom_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)
  all_goals first
    | exact (GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _).trans
        (congrArg _ (congrFun (Scheme.IdealSheafData.reesAlgebra_obj_X _) 1))
    | exact (GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _).trans
        (congrArg _ ((GradedQuasicoherentAlgebra.pullback_obj_obj_X _ _ _).trans
          (congrArg _ (congrFun (Scheme.IdealSheafData.reesAlgebra_obj_X _) 1))))

/-- Degree-one part of `normalConeAlgebraPullbackHom sq` agrees with `conormalCartesianMap sq`,
after the comparison isomorphisms identifying conormal with degree one. (Statement from
b3a8bc749f57, grok-1215-c81z.) -/
private theorem conormalCartesianDegreeOne {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (sq : IsPullback i' g r i) :
    ((QuasicoherentSheaf.pullback g).map (eqToHom i.conormal_eq_degreeOne) ≫
      (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app
        i.normalConeAlgebra ≫
      GradedQuasicoherentAlgebra.degreeOne.map
        (Scheme.Hom.normalConeAlgebraPullbackHom sq) ≫
      eqToHom (i'.conormal_eq_degreeOne).symm).hom =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g i.conormal) ≫
        conormalCartesianMap sq := by
  -- The ideal pullback map along a composite, without the inverse comparison.
  have pc : ∀ {B A D : Scheme.{u}} (K : D.IdealSheafData) (f : A ⟶ D) (h : B ⟶ A),
      (Scheme.Modules.pullback h).map (K.pullbackSheafHom f) ≫ (K.comap f).pullbackSheafHom h =
        (Scheme.Modules.pullbackComp h f).hom.app K.sheaf ≫ K.pullbackSheafHom (h ≫ f) ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf (K.comap_comp h f)) := by
    intro B A D K f h
    rw [← HodgeAtoms.idealPullbackSheafHom_comp, Iso.hom_inv_id_app_assoc]
  -- The ideal pullback map along equal morphisms.
  have pcongr : ∀ {A D : Scheme.{u}} (K : D.IdealSheafData) {p q : A ⟶ D} (e : p = q),
      K.pullbackSheafHom p = (Scheme.Modules.pullbackCongr e).hom.app K.sheaf ≫
        K.pullbackSheafHom q ≫ eqToHom (by rw [e]) := by
    intro A D K p q e
    subst e
    simp [Scheme.Modules.pullbackCongr]
  -- Transport of an ideal along an equality, before the ideal pullback map.
  have peq : ∀ {A D : Scheme.{u}} (h : A ⟶ D) {K₀ K : D.IdealSheafData} (e : K₀ = K),
      (Scheme.Modules.pullback h).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf e)) ≫
        K.pullbackSheafHom h = K₀.pullbackSheafHom h ≫ eqToHom (by rw [e]) := by
    intro A D h K₀ K e
    subst e
    simp
  -- Right unit coherence, inverted.
  have runit : ∀ {A B : Scheme.{u}} (f : A ⟶ B) (M : B.Modules),
      (Scheme.Modules.pullbackId A).inv.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullbackComp (𝟙 A) f).hom.app M = eqToHom (by simp) := by
    intro A B f M
    rw [← cancel_epi ((Scheme.Modules.pullbackId A).hom.app ((Scheme.Modules.pullback f).obj M)),
      Iso.hom_inv_id_app_assoc, ← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 A) f).inv.app M),
      Iso.inv_hom_id_app, Scheme.Modules.pseudofunctor_right_unitality_app_assoc,
      eqToHom_trans, eqToHom_refl]
  -- `pullbackCongr` is a transport.
  have pce : ∀ {A B : Scheme.{u}} {a b : A ⟶ B} (e : a = b) (M : B.Modules),
      (Scheme.Modules.pullbackCongr e).hom.app M = eqToHom (by rw [e]) := by
    intro A B a b e M
    subst e
    simp [Scheme.Modules.pullbackCongr]
  -- `pullbackCongr` in the second variable, against the composition comparison.
  have pcc : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) {a b : B ⟶ C} (e : a = b) (M : C.Modules),
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr e).hom.app M) ≫
        (Scheme.Modules.pullbackComp f b).hom.app M =
      (Scheme.Modules.pullbackComp f a).hom.app M ≫ eqToHom (by rw [e]) := by
    intro A B C f a b e M
    subst e
    simp [Scheme.Modules.pullbackCongr]
  -- The module identity behind the comparison, for any ideal `J` and any factorization of the
  -- two immersions through opens (`ι`, `ι'`) with `jl' = j1 ≫ o`.
  have claim0 : ∀ {Ug Pg CR V CR' Ug' Pg' : Scheme.{u}} (J : Pg.IdealSheafData)
      (g : Ug' ⟶ Ug) (r : Pg' ⟶ Pg) (ι : CR ⟶ Pg) (jl : Ug ⟶ CR) (rV : V ⟶ CR)
      (j1 : Ug' ⟶ V) (ι' : CR' ⟶ Pg') (o : V ⟶ CR')
      (hA : g ≫ jl = j1 ≫ rV) (hC : 𝟙 Ug' ≫ j1 ≫ o = j1 ≫ o) (hB : rV ≫ ι = o ≫ ι' ≫ r)
      (hsq : g ≫ jl ≫ ι = ((j1 ≫ o) ≫ ι') ≫ r)
      (E : ((J.comap ι).comap rV).sheaf = (((J.comap r).comap ι').comap o).sheaf),
      (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback jl).map (J.pullbackSheafHom ι)) ≫
        (Scheme.Modules.pullbackComp g jl).hom.app (J.comap ι).sheaf ≫
        (Scheme.Modules.pullbackCongr hA).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1 rV).inv.app _ ≫
        (Scheme.Modules.pullback j1).map ((J.comap ι).pullbackSheafHom rV ≫ eqToHom E) =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp jl ι).hom.app J.sheaf) ≫
        (Scheme.Modules.pullbackComp g (jl ≫ ι)).hom.app J.sheaf ≫
        (Scheme.Modules.pullbackCongr hsq).hom.app J.sheaf ≫
        (Scheme.Modules.pullbackComp ((j1 ≫ o) ≫ ι') r).inv.app J.sheaf ≫
        (Scheme.Modules.pullback ((j1 ≫ o) ≫ ι')).map (J.pullbackSheafHom r) ≫
        (Scheme.Modules.pullbackComp (j1 ≫ o) ι').inv.app (J.comap r).sheaf ≫
        (Scheme.Modules.pullback (j1 ≫ o)).map ((J.comap r).pullbackSheafHom ι') ≫
        (Scheme.Modules.pullbackId Ug').inv.app _ ≫
        (Scheme.Modules.pullbackComp (𝟙 Ug') (j1 ≫ o)).hom.app _ ≫
        (Scheme.Modules.pullbackCongr hC).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1 o).inv.app _ ≫
        (Scheme.Modules.pullback j1).map (((J.comap r).comap ι').pullbackSheafHom o) := by
    intro Ug Pg CR V CR' Ug' Pg' J g r ι jl rV j1 ι' o hA hC hB hsq E
    -- Left side: move the ideal map along `ι` to the right and combine along `rV ≫ ι`.
    conv_lhs =>
      rw [← Functor.comp_map (Scheme.Modules.pullback jl) (Scheme.Modules.pullback g),
        (Scheme.Modules.pullbackComp g jl).hom.naturality_assoc,
        (Scheme.Modules.pullbackCongr hA).hom.naturality_assoc,
        (Scheme.Modules.pullbackComp j1 rV).inv.naturality_assoc, Functor.comp_map,
        ← Functor.map_comp, ← Category.assoc ((Scheme.Modules.pullback rV).map _), pc, pcongr J hB]
    -- Right side: the same along `ι'` and `o`.
    conv_rhs =>
      rw [(Scheme.Modules.pullbackComp (j1 ≫ o) ι').inv.naturality_assoc, Functor.comp_map,
        ← Functor.map_comp_assoc, pc,
        ← Category.assoc ((Scheme.Modules.pullbackId Ug').inv.app _), runit, pce hC,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        (Scheme.Modules.pullbackComp j1 o).inv.naturality_assoc, Functor.comp_map,
        ← Functor.map_comp (Scheme.Modules.pullback j1),
        Functor.map_comp (Scheme.Modules.pullback o), Functor.map_comp (Scheme.Modules.pullback o),
        Category.assoc ((Scheme.Modules.pullback o).map _),
        Category.assoc ((Scheme.Modules.pullback o).map _), peq _ (J.comap_comp ι' r),
        ← Category.assoc ((Scheme.Modules.pullback o).map (J.pullbackSheafHom _)), pc]
    simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans]
    -- The structural isomorphisms on both sides agree.
    have key : (Scheme.Modules.pullbackComp g jl).hom.app
          ((Scheme.Modules.pullback ι).obj J.sheaf) ≫
        (Scheme.Modules.pullbackCongr hA).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1 rV).inv.app _ ≫
        (Scheme.Modules.pullback j1).map ((Scheme.Modules.pullbackComp rV ι).hom.app J.sheaf) ≫
        (Scheme.Modules.pullback j1).map ((Scheme.Modules.pullbackCongr hB).hom.app J.sheaf) =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp jl ι).hom.app J.sheaf) ≫
        (Scheme.Modules.pullbackComp g (jl ≫ ι)).hom.app J.sheaf ≫
        (Scheme.Modules.pullbackCongr hsq).hom.app J.sheaf ≫
        (Scheme.Modules.pullbackComp ((j1 ≫ o) ≫ ι') r).inv.app J.sheaf ≫
        (Scheme.Modules.pullbackComp (j1 ≫ o) ι').inv.app _ ≫
        (Scheme.Modules.pullbackComp j1 o).inv.app _ ≫
        (Scheme.Modules.pullback j1).map
          ((Scheme.Modules.pullback o).map ((Scheme.Modules.pullbackComp ι' r).hom.app J.sheaf)) ≫
        (Scheme.Modules.pullback j1).map
          ((Scheme.Modules.pullbackComp o (ι' ≫ r)).hom.app J.sheaf) := by
      rw [← cancel_mono ((Scheme.Modules.pullbackComp j1 (o ≫ ι' ≫ r)).hom.app J.sheaf)]
      simp only [Category.assoc]
      conv_lhs =>
        rw [pcc j1 hB,
          Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
          Iso.inv_hom_id_app_assoc,
          Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc]
      conv_rhs =>
        rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app j1 o,
          ← Functor.comp_map (Scheme.Modules.pullback o) (Scheme.Modules.pullback j1),
          (Scheme.Modules.pullbackComp j1 o).hom.naturality_assoc, Iso.inv_hom_id_app_assoc,
          Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
          Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc,
          Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc g jl,
          pce hsq]
      simp only [eqToHom_trans, eqToHom_trans_assoc]
    rw [← reassoc_of% key]
  have pci : ∀ {A B : Scheme.{u}} {a b : A ⟶ B} (e : a = b) (M : B.Modules),
      (Scheme.Modules.pullbackCongr e).inv.app M = eqToHom (by rw [e]) := by
    intro A B a b e M
    subst e
    simp [Scheme.Modules.pullbackCongr]
  -- The same identity with the factorizations `jl ≫ ι = i`, `jl' ≫ ι' = i'`, `j1 ≫ o = jl'`.
  have claim : ∀ {Ug Pg CR V CR' Ug' Pg' : Scheme.{u}} (J : Pg.IdealSheafData)
      (g : Ug' ⟶ Ug) (r : Pg' ⟶ Pg) (ι : CR ⟶ Pg) (jl : Ug ⟶ CR) (rV : V ⟶ CR)
      (j1 : Ug' ⟶ V) (ι' : CR' ⟶ Pg') (jl' : Ug' ⟶ CR') (o : V ⟶ CR')
      (i : Ug ⟶ Pg) (i' : Ug' ⟶ Pg')
      (hjl : jl ≫ ι = i) (hjl' : jl' ≫ ι' = i') (hjo : j1 ≫ o = jl')
      (hA : g ≫ jl = j1 ≫ rV) (hC : 𝟙 Ug' ≫ jl' = j1 ≫ o) (hB : rV ≫ ι = o ≫ ι' ≫ r)
      (hsq : g ≫ i = i' ≫ r)
      (E : ((J.comap ι).comap rV).sheaf = (((J.comap r).comap ι').comap o).sheaf),
      (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback jl).map (J.pullbackSheafHom ι)) ≫
        (Scheme.Modules.pullbackComp g jl).hom.app (J.comap ι).sheaf ≫
        (Scheme.Modules.pullbackCongr hA).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1 rV).inv.app _ ≫
        (Scheme.Modules.pullback j1).map ((J.comap ι).pullbackSheafHom rV ≫ eqToHom E) =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp jl ι).hom.app J.sheaf ≫
          (Scheme.Modules.pullbackCongr hjl).hom.app J.sheaf) ≫
        (Scheme.Modules.pullbackComp g i).hom.app J.sheaf ≫
        (Scheme.Modules.pullbackCongr hsq).hom.app J.sheaf ≫
        (Scheme.Modules.pullbackComp i' r).inv.app J.sheaf ≫
        (Scheme.Modules.pullback i').map (J.pullbackSheafHom r) ≫
        (Scheme.Modules.pullbackCongr hjl').inv.app (J.comap r).sheaf ≫
        (Scheme.Modules.pullbackComp jl' ι').inv.app (J.comap r).sheaf ≫
        (Scheme.Modules.pullback jl').map ((J.comap r).pullbackSheafHom ι') ≫
        (Scheme.Modules.pullbackId Ug').inv.app _ ≫
        (Scheme.Modules.pullbackComp (𝟙 Ug') jl').hom.app _ ≫
        (Scheme.Modules.pullbackCongr hC).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1 o).inv.app _ ≫
        (Scheme.Modules.pullback j1).map (((J.comap r).comap ι').pullbackSheafHom o) := by
    intro Ug Pg CR V CR' Ug' Pg' J g r ι jl rV j1 ι' jl' o i i' hjl hjl' hjo hA hC hB hsq E
    subst hjl hjl' hjo
    rw [pce (rfl : jl ≫ ι = jl ≫ ι), pci (rfl : (j1 ≫ o) ≫ ι' = (j1 ≫ o) ≫ ι'), eqToHom_refl,
      eqToHom_refl, Category.comp_id, Category.id_comp]
    exact claim0 J g r ι jl rV j1 ι' o hA hC hB hsq E
  -- Transport tools.
  have eqHom1 : ∀ {Y : Scheme.{u}} {A B : GradedQuasicoherentAlgebra Y} (e : A = B),
      (eqToHom e).hom.hom.hom 1 =
        eqToHom (congrFun (congrArg (fun C => C.obj.X) e) 1) := by
    intro Y A B e
    cases e
    rfl
  have eqHomQS : ∀ {Y : Scheme.{u}} {F G : QuasicoherentSheaf Y} (e : F = G),
      (eqToHom e).hom = eqToHom (congrArg (fun F => F.obj) e) := by
    intro Y F G e
    cases e
    rfl
  apply eq_of_heq
  refine (heq_eqToHom_comp_iff _ _ _).2 ?_
  simp only [ObjectProperty.FullSubcategory.comp_hom, eqToHom_map, eqHomQS,
    GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_hom,
    GradedQuasicoherentAlgebra.degree_map_hom, Scheme.Hom.normalConeAlgebraPullbackHom_def,
    CommMon.comp_hom, GradedObject.categoryOfGradedObjects_comp, eqHom1]
  refine (eqToHom_comp_heq_iff _ _ _).2 ((eqToHom_comp_heq_iff _ _ _).2
    ((comp_eqToHom_heq_iff _ _ _).2 ((eqToHom_comp_heq_iff _ _ _).2
      ((comp_eqToHom_heq_iff _ _ _).2 ((eqToHom_comp_heq_iff _ _ _).2 ?_)))))
  -- More transport tools.
  have inv1 : ∀ {X : Scheme.{u}} {A B : GradedQuasicoherentAlgebra X} (φ : A ⟶ B) [IsIso φ],
      (inv φ).hom.hom.hom 1 = inv (φ.hom.hom.hom 1) := by
    intro X A B φ _
    apply Eq.symm
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← GradedObject.categoryOfGradedObjects_comp, ← CommMon.comp_hom,
      ← ObjectProperty.FullSubcategory.comp_hom, IsIso.hom_inv_id]
    rfl
  have map_heq : ∀ {Y Z : Scheme.{u}} (F : Y.Modules ⥤ Z.Modules) {A B A' B' : Y.Modules}
      {f : A ⟶ B} {f' : A' ⟶ B'}, A = A' → B = B' → f ≍ f' → F.map f ≍ F.map f' := by
    intro Y Z F A B A' B' f f' hA hB hf
    subst hA hB
    cases hf
    rfl
  have inv_heq : ∀ {Y : Scheme.{u}} {A B A' B' : Y.Modules} {f : A ⟶ B} {f' : A' ⟶ B'}
      [IsIso f] [IsIso f'], A = A' → B = B' → f ≍ f' → inv f ≍ inv f' := by
    intro Y A B A' B' f f' _ _ hA hB hf
    subst hA hB
    cases hf
    rfl
  have objX1 : ∀ {A B : Scheme.{u}} (f : A ⟶ B) (K K' : B.IdealSheafData), K ^ 1 = K' →
      ((GradedQuasicoherentAlgebra.pullback f).obj K.reesAlgebra).obj.X 1 =
        (Scheme.Modules.pullback f).obj K'.sheaf := by
    intro A B f K K' e
    simp only [GradedQuasicoherentAlgebra.pullback_obj_obj_X,
      Scheme.IdealSheafData.reesAlgebra_obj_X, e]
  have objX2 : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (h : B ⟶ C) (K K' : C.IdealSheafData),
      K ^ 1 = K' →
      ((GradedQuasicoherentAlgebra.pullback f).obj
          ((GradedQuasicoherentAlgebra.pullback h).obj K.reesAlgebra)).obj.X 1 =
        (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback h).obj K'.sheaf) := by
    intro A B C f h K K' e
    simp only [GradedQuasicoherentAlgebra.pullback_obj_obj_X,
      Scheme.IdealSheafData.reesAlgebra_obj_X, e]
  -- One Rees square, with the two sides' middle schemes spelled separately.
  have Mheq2 : ∀ {A B C D D' : Scheme.{u}} (g₀ : A ⟶ B) (jl₀ : B ⟶ C) (j₀ : A ⟶ D)
      (rV₀ : D ⟶ C) (j₀' : A ⟶ D') (rV₀' : D' ⟶ C)
      (hA₀ : g₀ ≫ jl₀ = j₀ ≫ rV₀) (hA₀' : g₀ ≫ jl₀ = j₀' ≫ rV₀') (K K' : C.IdealSheafData)
      (T : D.Modules) (T' : D'.Modules)
      (e : (K.comap rV₀).sheaf = T) (e' : (K'.comap rV₀').sheaf = T'), D = D' → j₀ ≍ j₀' →
      rV₀ ≍ rV₀' → K = K' → T ≍ T' →
      (Scheme.Modules.pullbackComp g₀ jl₀).hom.app K.sheaf ≫
          (Scheme.Modules.pullbackCongr hA₀).hom.app _ ≫
          (Scheme.Modules.pullbackComp j₀ rV₀).inv.app _ ≫
          (Scheme.Modules.pullback j₀).map (K.pullbackSheafHom rV₀ ≫ eqToHom e) ≍
        (Scheme.Modules.pullbackComp g₀ jl₀).hom.app K'.sheaf ≫
          (Scheme.Modules.pullbackCongr hA₀').hom.app _ ≫
          (Scheme.Modules.pullbackComp j₀' rV₀').inv.app _ ≫
          (Scheme.Modules.pullback j₀').map (K'.pullbackSheafHom rV₀' ≫ eqToHom e') := by
    intro A B C D D' g₀ jl₀ j₀ rV₀ j₀' rV₀' hA₀ hA₀' K K' T T' e e' hD hj hr hK hT
    subst hD
    obtain rfl := eq_of_heq hj
    obtain rfl := eq_of_heq hr
    obtain rfl := eq_of_heq hT
    subst hK
    rfl
  -- Degree one of the Rees comparison, from `reesCartesianDegreeOne`.
  have rees1 : ∀ {X X' U₀ U₀' : Scheme.{u}} {j : X ⟶ U₀} {j' : X' ⟶ U₀'} {g₀ : X' ⟶ X}
      {fU : U₀' ⟶ U₀} [IsClosedImmersion j] (h : IsPullback j' g₀ fU j),
      (Scheme.Hom.reesAlgebraPullbackHomOfIsPullback h).hom.hom.hom 1 ≍
        (((GradedQuasicoherentAlgebra.pullbackDegreeIso g₀ 1).inv.app
          ((GradedQuasicoherentAlgebra.pullback j).obj j.ker.reesAlgebra)) ≫
          GradedQuasicoherentAlgebra.degreeOne.map
            (Scheme.Hom.reesAlgebraPullbackHomOfIsPullback h)).hom := by
    intro X X' U₀ U₀' j j' g₀ fU _ h
    refine HEq.symm ?_
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_hom,
      GradedQuasicoherentAlgebra.degree_map_hom]
    exact (eqToHom_comp_heq_iff _ _ _).2 ((eqToHom_comp_heq_iff _ _ _).2
      ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl))
  -- The concrete squares.
  have h1 := Scheme.Hom.isPullback_liftPreimageCoborder sq
  have h2 := Scheme.Hom.isPullback_liftPreimageCoborder_homOfLE sq
  have hB : (r ∣_ i.coborderRange) ≫ i.coborderRange.ι =
      P'.homOfLE (Scheme.Hom.preimage_coborderRange_le sq) ≫ i'.coborderRange.ι ≫ r := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hK' : i'.liftCoborder.ker = (i.ker.comap r).comap i'.coborderRange.ι := by
    rw [Scheme.Hom.ker_liftCoborder, Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq]
  have hK1 : (Scheme.Hom.liftPreimageCoborder sq).ker =
      ((i.ker.comap r).comap i'.coborderRange.ι).comap
        (P'.homOfLE (Scheme.Hom.preimage_coborderRange_le sq)) := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ h2, hK']
  have hKl : i.liftCoborder.ker = i.ker.comap i.coborderRange.ι := Scheme.Hom.ker_liftCoborder i
  have hE : (i.ker.comap i.coborderRange.ι).comap (r ∣_ i.coborderRange) =
      ((i.ker.comap r).comap i'.coborderRange.ι).comap
        (P'.homOfLE (Scheme.Hom.preimage_coborderRange_le sq)) := by
    rw [← hKl, ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ h1, hK1]
  have Mheq0 : ∀ {A B C D : Scheme.{u}} (g₀ : A ⟶ B) (jl₀ : B ⟶ C) (j₀ : A ⟶ D) (rV₀ : D ⟶ C)
      (hA₀ : g₀ ≫ jl₀ = j₀ ≫ rV₀) (K K' : C.IdealSheafData) (T : D.Modules)
      (e : (K.comap rV₀).sheaf = T), K = K' → T = (K'.comap rV₀).sheaf →
      (Scheme.Modules.pullbackComp g₀ jl₀).hom.app K.sheaf ≫
          (Scheme.Modules.pullbackCongr hA₀).hom.app _ ≫
          (Scheme.Modules.pullbackComp j₀ rV₀).inv.app _ ≫
          (Scheme.Modules.pullback j₀).map (K.pullbackSheafHom rV₀ ≫ eqToHom e) ≍
        (Scheme.Modules.pullbackComp g₀ jl₀).hom.app K'.sheaf ≫
          (Scheme.Modules.pullbackCongr hA₀).hom.app _ ≫
          (Scheme.Modules.pullbackComp j₀ rV₀).inv.app _ ≫
          (Scheme.Modules.pullback j₀).map (K'.pullbackSheafHom rV₀) := by
    intro A B C D g₀ jl₀ j₀ rV₀ hA₀ K K' T e hK hT
    subst hK hT
    simp
  have strip3 : ∀ {C : Type (u + 1)} [Category.{u} C] {W X Y' Z Z' : C} (a : W ⟶ X)
      (b : X ⟶ Y') (c : Y' ⟶ Z) (p : Z = Z'), a ≫ b ≫ c ≫ eqToHom p ≍ a ≫ b ≫ c := by
    intro C _ W X Y' Z Z' a b c p
    subst p
    simp
  -- The concrete module equation.
  -- The concrete module equation, over any factorization through a middle scheme `V`.
  have hEqGen : ∀ {V : Scheme.{u}} (j1 : U' ⟶ V) (rV : V ⟶ i.coborderRange)
      (o : V ⟶ i'.coborderRange) (hjo : j1 ≫ o = i'.liftCoborder)
      (hA : g ≫ i.liftCoborder = j1 ≫ rV) (hC : 𝟙 U' ≫ i'.liftCoborder = j1 ≫ o)
      (hB : rV ≫ i.coborderRange.ι = o ≫ i'.coborderRange.ι ≫ r)
      (E : ((i.ker.comap i.coborderRange.ι).comap rV).sheaf =
        (((i.ker.comap r).comap i'.coborderRange.ι).comap o).sheaf)
      [IsIso (((i.ker.comap r).comap i'.coborderRange.ι).pullbackSheafHom o)],
      ((Scheme.Modules.pullbackComp g i.liftCoborder).hom.app
          (i.ker.comap i.coborderRange.ι).sheaf ≫
        (Scheme.Modules.pullbackCongr hA).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1
          rV).inv.app _ ≫
        (Scheme.Modules.pullback j1).map
          ((i.ker.comap i.coborderRange.ι).pullbackSheafHom rV ≫
            eqToHom E)) ≫
      inv ((Scheme.Modules.pullbackComp (𝟙 U') i'.liftCoborder).hom.app
          ((i.ker.comap r).comap i'.coborderRange.ι).sheaf ≫
        (Scheme.Modules.pullbackCongr hC).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1
          o).inv.app _ ≫
        (Scheme.Modules.pullback j1).map
          (((i.ker.comap r).comap i'.coborderRange.ι).pullbackSheafHom
            o)) ≫
      (Scheme.Modules.pullbackId U').hom.app
        ((Scheme.Modules.pullback i'.liftCoborder).obj
          ((i.ker.comap r).comap i'.coborderRange.ι).sheaf) =
      (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback i.liftCoborder).map
              (inv (i.ker.pullbackSheafHom i.coborderRange.ι)) ≫
            (Scheme.Modules.pullbackComp i.liftCoborder i.coborderRange.ι).hom.app i.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr i.liftCoborder_ι).hom.app i.ker.sheaf) ≫
        (Scheme.Modules.pullbackComp g i).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr sq.w.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i' r).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom r) ≫
        (Scheme.Modules.pullbackCongr i'.liftCoborder_ι).inv.app (i.ker.comap r).sheaf ≫
        (Scheme.Modules.pullbackComp i'.liftCoborder i'.coborderRange.ι).inv.app
          (i.ker.comap r).sheaf ≫
        (Scheme.Modules.pullback i'.liftCoborder).map
          ((i.ker.comap r).pullbackSheafHom i'.coborderRange.ι) := by
    intro V j1 rV o hjo hA hC hB E _
    have hc := claim i.ker g r i.coborderRange.ι i.liftCoborder rV j1 i'.coborderRange.ι
      i'.liftCoborder o i i' i.liftCoborder_ι i'.liftCoborder_ι hjo hA hC hB sq.w.symm E
    rw [← cancel_mono ((Scheme.Modules.pullbackId U').inv.app _ ≫
      (Scheme.Modules.pullbackComp (𝟙 U') i'.liftCoborder).hom.app
          ((i.ker.comap r).comap i'.coborderRange.ι).sheaf ≫
        (Scheme.Modules.pullbackCongr hC).hom.app _ ≫
        (Scheme.Modules.pullbackComp j1
          o).inv.app _ ≫
        (Scheme.Modules.pullback j1).map
          (((i.ker.comap r).comap i'.coborderRange.ι).pullbackSheafHom
            o))]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← cancel_epi ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback i.liftCoborder).map
      (i.ker.pullbackSheafHom i.coborderRange.ι)))]
    simp only [Functor.map_comp, Functor.map_inv, Category.assoc, IsIso.hom_inv_id_assoc] at hc ⊢
    exact hc
  have hEq := hEqGen (Scheme.Hom.liftPreimageCoborder sq) (r ∣_ i.coborderRange)
    (P'.homOfLE (Scheme.Hom.preimage_coborderRange_le sq))
    (Scheme.Hom.liftPreimageCoborder_homOfLE sq) h1.w.symm h2.w.symm hB
    (congrArg Scheme.IdealSheafData.sheaf hE)
  refine HEq.trans ?_ ((heq_of_eq hEq).trans ?_)
  · refine heq_comp ?_ ?_ ?_ ?hM1 (heq_comp ?_ ?_ ?_ ?hM2 ?hpid)
    case hM1 =>
      refine (rees1 h1).trans ?_
      refine (heq_of_eq (reesCartesianDegreeOne h1)).trans ?_
      refine (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 ?_)
      refine Mheq2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
      · rfl
      · exact HEq.rfl
      · exact HEq.rfl
      · exact (pow_one _).trans hKl
      · exact heq_of_eq (congrArg Scheme.IdealSheafData.sheaf ((pow_one _).trans hK1))
    case hM2 =>
      rw [inv1]
      refine inv_heq ?_ ?_ ((rees1 h2).trans ((heq_of_eq (reesCartesianDegreeOne h2)).trans
        ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
          (Mheq0 _ _ _ _ _ _ _ _ _ ((pow_one _).trans hK')
            (congrArg Scheme.IdealSheafData.sheaf ((pow_one _).trans hK1)))))))
      · exact objX2 _ _ _ _ ((pow_one _).trans hK')
      · exact objX1 _ _ _ ((pow_one _).trans hK1)
    case hpid =>
      refine (comp_eqToHom_heq_iff _ _ _).2 ?_
      simp only [GradedQuasicoherentAlgebra.pullbackId_hom_app_hom_hom_hom]
      refine (eqToHom_comp_heq_iff _ _ _).2 ?_
      exact congr_arg_heq (fun M => (Scheme.Modules.pullbackId U').hom.app M)
        (objX1 _ _ _ ((pow_one _).trans hK'))
    all_goals first
      | exact objX2 _ _ _ _ ((pow_one _).trans hKl)
      | exact objX1 _ _ _ ((pow_one _).trans hK1)
      | exact objX1 _ _ _ ((pow_one _).trans hK')
      | exact objX2 _ _ _ _ ((pow_one _).trans hK')
      | exact (Scheme.Hom.normalConeAlgebra_obj_X i' 1).trans
          (congrArg (fun K => (Scheme.Modules.pullback i'.liftCoborder).obj K.sheaf)
            ((pow_one _).trans hK'))
  · unfold conormalCartesianMap
    refine heq_comp ?_ ?_ ?_ ?hcO (heq_comp ?_ ?_ ?_ HEq.rfl (heq_comp ?_ ?_ ?_ HEq.rfl
      (heq_comp ?_ ?_ ?_ HEq.rfl (heq_comp ?_ ?_ ?_ ?hr ?hcO'))))
    case hcO =>
      refine map_heq _ (by rw [Scheme.Hom.conormal_obj, hKl]) rfl ?_
      simp only [Scheme.Hom.conormalObjIsoPullbackKer_hom,
        Scheme.Hom.normalConeAlgebraObjXIsoPullbackKerPow_hom]
      refine (heq_eqToHom_comp_iff _ _ _).2 ((heq_comp_eqToHom_iff _ _ _).2
        ((heq_eqToHom_comp_iff _ _ _).2 ?_))
      exact congr_arg_heq (fun K : P.IdealSheafData =>
        (Scheme.Modules.pullback i.liftCoborder).map (inv (K.pullbackSheafHom i.coborderRange.ι)) ≫
          (Scheme.Modules.pullbackComp i.liftCoborder i.coborderRange.ι).hom.app K.sheaf ≫
          (Scheme.Modules.pullbackCongr i.liftCoborder_ι).hom.app K.sheaf) (pow_one i.ker).symm
    case hr =>
      exact map_heq _ rfl (congrArg Scheme.IdealSheafData.sheaf
        (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm) (comp_eqToHom_heq _ _).symm
    case hcO' =>
      simp only [Scheme.Hom.conormalObjIsoPullbackKer_inv,
        Scheme.Hom.normalConeAlgebraObjXIsoPullbackKerPow_inv, Category.assoc, eqToHom_trans]
      refine (heq_eqToHom_comp_iff _ _ _).2 ((heq_comp_eqToHom_iff _ _ _).2
        (HEq.trans ?_ (strip3 _ _ _ _).symm))
      exact congr_arg_heq (fun K : P'.IdealSheafData =>
        (Scheme.Modules.pullbackCongr i'.liftCoborder_ι).inv.app K.sheaf ≫
          (Scheme.Modules.pullbackComp i'.liftCoborder i'.coborderRange.ι).inv.app K.sheaf ≫
          (Scheme.Modules.pullback i'.liftCoborder).map (K.pullbackSheafHom i'.coborderRange.ι))
        ((Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq).symm.trans (pow_one _).symm)
    all_goals first
      | rfl
      | (rw [Scheme.Hom.conormal_obj, hKl])
      | (rw [Scheme.Hom.conormal_obj, hK'])
      | (rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sq])


/-- Graded comparison behind the flat cartesian diagram of normal cones. Let
`a : g^* (I/I²) ⟶ I'/I'²` be the degree-one part of `normalConeAlgebraPullbackHom sq`, through
`conormal_eq_degreeOne` and `pullbackDegreeIso`. Then `Sym a` followed by
`Sym (I'/I'²) ⟶ ⨁ₙ I'ⁿ/I'ⁿ⁺¹` equals `Sym (g^* (I/I²)) ⟶ g^* Sym (I/I²)` followed by the pullback
of `Sym (I/I²) ⟶ ⨁ₙ Iⁿ/Iⁿ⁺¹` and by `normalConeAlgebraPullbackHom sq`. Both are maps out of a
symmetric algebra, so they are compared in degree one. -/
private theorem normalConeFlatCartesianSymmetricAlgebra
    {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (sq : IsPullback i' g r i) :
    (gradedSymmetricAlgebra U').map
        ((QuasicoherentSheaf.pullback g).map (eqToHom i.conormal_eq_degreeOne) ≫
          (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app i.normalConeAlgebra ≫
          GradedQuasicoherentAlgebra.degreeOne.map (Scheme.Hom.normalConeAlgebraPullbackHom sq) ≫
          eqToHom i'.conormal_eq_degreeOne.symm) ≫
        i'.symmetricAlgebraToNormalConeAlgebra =
      symmetricAlgebraPullbackToPullback g i.conormal ≫
        (GradedQuasicoherentAlgebra.pullback g).map i.symmetricAlgebraToNormalConeAlgebra ≫
          Scheme.Hom.normalConeAlgebraPullbackHom sq := by
  set a : (QuasicoherentSheaf.pullback g).obj i.conormal ⟶ i'.conormal :=
    (QuasicoherentSheaf.pullback g).map (eqToHom i.conormal_eq_degreeOne) ≫
      (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app i.normalConeAlgebra ≫
      GradedQuasicoherentAlgebra.degreeOne.map (Scheme.Hom.normalConeAlgebraPullbackHom sq) ≫
      eqToHom i'.conormal_eq_degreeOne.symm with ha
  -- Naturality of `F ≅ Sym¹ F` in `F`, at `a`.
  have nat1 : (gradedSymmetricAlgebraDegreeOneIso U').inv.app _ ≫
      GradedQuasicoherentAlgebra.degreeOne.map ((gradedSymmetricAlgebra U').map a) =
      a ≫ (gradedSymmetricAlgebraDegreeOneIso U').inv.app _ :=
    ((gradedSymmetricAlgebraDegreeOneIso U').inv.naturality a).symm
  -- Naturality of `g^* (A₁) ≅ (g^* A)₁` in `A`, at `Sym (I/I²) ⟶ ⨁ₙ Iⁿ/Iⁿ⁺¹`.
  have nat2 : (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app _ ≫
      GradedQuasicoherentAlgebra.degreeOne.map
        ((GradedQuasicoherentAlgebra.pullback g).map i.symmetricAlgebraToNormalConeAlgebra) =
      (QuasicoherentSheaf.pullback g).map
        (GradedQuasicoherentAlgebra.degreeOne.map i.symmetricAlgebraToNormalConeAlgebra) ≫
      (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app _ :=
    ((GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.naturality _).symm
  apply gradedSymmetricAlgebra_hom_ext
  rw [← cancel_epi ((gradedSymmetricAlgebraDegreeOneIso U').inv.app _)]
  rw [Functor.map_comp, reassoc_of% nat1,
    Scheme.Hom.degreeOne_map_symmetricAlgebraToNormalConeAlgebra, Iso.inv_hom_id_app_assoc,
    Functor.map_comp, Functor.map_comp, symmetricAlgebraPullbackToPullback_degreeOne_assoc]
  rw [reassoc_of% nat2, ← Functor.map_comp_assoc,
    Scheme.Hom.degreeOne_map_symmetricAlgebraToNormalConeAlgebra, Iso.inv_hom_id_app_assoc, ha]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Diagram over `U` behind the flat cartesian comparison of normal cones. For the cone map
`q` of `normalConeFlatCartesianGeometry` (its left part is `normalConeToPullback` followed by the
first projection), `q` followed by the embedding of the normal cone of `i` into its normal sheaf
equals, after `Over.map g`, the embedding for `i'` followed by `Spec (Sym a)`, then the projection
`relativeSpecSymmetricAlgebraPullbackFst g (I/I²)`. Here `a : g^* (I/I²) ⟶ I'/I'²` is the
degree-one part of `normalConeAlgebraPullbackHom sq`. -/
private theorem normalConeFlatCartesianDiagram
    {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (sq : IsPullback i' g r i)
    (q : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase)
    (hq : q.left = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _) :
    q ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver =
      (Over.map g).map ((MorphismProperty.Over.forget _ _ U').map
          (i'.normalConeToNormalSheafOver ≫ (relativeSpec U').map ((symmetricAlgebra U').map
            ((QuasicoherentSheaf.pullback g).map (eqToHom i.conormal_eq_degreeOne) ≫
              (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app i.normalConeAlgebra ≫
              GradedQuasicoherentAlgebra.degreeOne.map
                (Scheme.Hom.normalConeAlgebraPullbackHom sq) ≫
              eqToHom i'.conormal_eq_degreeOne.symm)).op)) ≫
        relativeSpecSymmetricAlgebraPullbackFst g i.conormal := by
  set a : (QuasicoherentSheaf.pullback g).obj i.conormal ⟶ i'.conormal :=
    (QuasicoherentSheaf.pullback g).map (eqToHom i.conormal_eq_degreeOne) ≫
      (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app i.normalConeAlgebra ≫
      GradedQuasicoherentAlgebra.degreeOne.map (Scheme.Hom.normalConeAlgebraPullbackHom sq) ≫
      eqToHom i'.conormal_eq_degreeOne.symm with ha
  -- The comparison of algebras on direct sums, from the graded comparison.
  have hAlg : (QuasicoherentAlgebra.pullback g).map
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
          i.symmetricAlgebraToNormalConeAlgebra) ≫
      Scheme.Hom.normalConeQuasicoherentAlgebraPullbackHom sq =
      (pullbackSymmetricAlgebraIso g i.conormal).hom ≫
        GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
          ((gradedSymmetricAlgebra U').map a ≫ i'.symmetricAlgebraToNormalConeAlgebra) := by
    have hSa : GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
        ((gradedSymmetricAlgebra U').map a ≫ i'.symmetricAlgebraToNormalConeAlgebra) =
        GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
          (symmetricAlgebraPullbackToPullback g i.conormal ≫
            (GradedQuasicoherentAlgebra.pullback g).map i.symmetricAlgebraToNormalConeAlgebra ≫
              Scheme.Hom.normalConeAlgebraPullbackHom sq) :=
      congrArg _ (normalConeFlatCartesianSymmetricAlgebra sq)
    rw [hSa, Scheme.Hom.normalConeQuasicoherentAlgebraPullbackHom_def,
      ← pullbackToQuasicoherentAlgebraIso_hom_app_comp_map_pullbackGradedSymmetricAlgebraIso_hom,
      Category.assoc, ← Functor.map_comp, ← pullbackGradedSymmetricAlgebraIso_inv,
      Iso.hom_inv_id_assoc, Functor.map_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _)
      ((GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso g).hom.naturality
        i.symmetricAlgebraToNormalConeAlgebra)
  -- Underlying scheme morphisms of the two embeddings into normal sheaves.
  have h1 : ((MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver).left =
      CommMon.relativeSpecMap (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
        i.symmetricAlgebraToNormalConeAlgebra).hom :=
    (Scheme.Hom.normalConeToNormalSheafOver_left i).trans
      (Scheme.Hom.normalConeToNormalSheaf_eq_relativeSpecMap i)
  have h2 : ((MorphismProperty.Over.forget _ _ U').map (i'.normalConeToNormalSheafOver ≫
      (relativeSpec U').map ((symmetricAlgebra U').map a).op)).left =
      CommMon.relativeSpecMap (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
        i'.symmetricAlgebraToNormalConeAlgebra).hom ≫
        CommMon.relativeSpecMap ((symmetricAlgebra U').map a).hom :=
    congrArg₂ (· ≫ ·) ((Scheme.Hom.normalConeToNormalSheafOver_left i').trans
      (Scheme.Hom.normalConeToNormalSheaf_eq_relativeSpecMap i')) (relativeSpec_map_left _)
  have hAlg' := congrArg (fun φ => CommMon.relativeSpecMap φ.hom ≫
    relativeSpecPullbackFst ((symmetricAlgebra U).obj i.conormal) g) hAlg
  simp only [ObjectProperty.FullSubcategory.comp_hom, CommMon.relativeSpecMap_comp,
    Functor.map_comp, Category.assoc] at hAlg'
  apply Over.OverMorphism.ext
  have hL : (q ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver).left =
      q.left ≫ ((MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver).left :=
    rfl
  rw [hL, Over.comp_left, Over.map_map_left, h1, h2,
    relativeSpecSymmetricAlgebraPullbackFst_left, hq]
  -- `rw [Category.assoc]` does not match these composites of relative spectra, so the
  -- reassociations are applied as terms.
  exact (Category.assoc _ _ _).trans ((Scheme.Hom.normalConeToPullback_fst_assoc sq _).trans
    ((congrArg (_ ≫ ·) (relativeSpecMap_pullback_map_relativeSpecPullbackFst _ g
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
        i.symmetricAlgebraToNormalConeAlgebra)).symm).trans
      (hAlg'.trans (Category.assoc _ _ _).symm)))

/-- The native normal-sheaf degree-one evaluation commutes with arbitrary Cartesian base change. -/
theorem normalConeNativeCartesianCompatibility
    {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (sq : IsPullback i' g r i)
    (q : (Over.map g).obj (Over.mk i'.normalConeToBase) ⟶ Over.mk i.normalConeToBase)
    (hq : q.left = Scheme.Hom.normalConeToPullback sq ≫ pullback.fst _ _)
    (T : Over U') (c : T ⟶ Over.mk i'.normalConeToBase) :
let T₀ := (Over.map g).obj T
let c₀ := (Over.map g).map c ≫ q
let z : (PB T₀).obj i.conormal.obj ⟶ (PB T₀).obj (UnitModule U) :=
  relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T₀
      (c₀ ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
    (Scheme.Modules.pullbackObjUnitIso T₀.hom).inv
let z' : (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') :=
  relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
      (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
    (Scheme.Modules.pullbackObjUnitIso T.hom).inv
z ≫ (Scheme.Modules.pullbackComp T.hom g).inv.app (UnitModule U) ≫
  (PB T).map (Scheme.Modules.pullbackObjUnitIso g).hom =
(Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
  (PB T).map (conormalCartesianMap sq) ≫ z' := by
  set a : (QuasicoherentSheaf.pullback g).obj i.conormal ⟶ i'.conormal :=
    (QuasicoherentSheaf.pullback g).map (eqToHom i.conormal_eq_degreeOne) ≫
      (GradedQuasicoherentAlgebra.pullbackDegreeIso g 1).inv.app i.normalConeAlgebra ≫
      GradedQuasicoherentAlgebra.degreeOne.map (Scheme.Hom.normalConeAlgebraPullbackHom sq) ≫
      eqToHom i'.conormal_eq_degreeOne.symm with ha_def
  set e := QuasicoherentSheaf.pullback_obj_obj g i.conormal with he_def
  have ha : eqToHom e.symm ≫ a.hom = conormalCartesianMap sq :=
    (Iso.inv_comp_eq (eqToIso e)).2 (conormalCartesianDegreeOne sq)
  set E := (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver with hE_def
  set E' := (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver with hE'_def
  set S := (MorphismProperty.Over.forget _ _ U').map
    ((relativeSpec U').map ((symmetricAlgebra U').map a).op) with hS_def
  set t := c ≫ E' with ht_def
  set π := relativeSpecSymmetricAlgebraPullbackFst g i.conormal with hπ_def
  have hpt : ((Over.map g).map c ≫ q) ≫ E = (Over.map g).map (t ≫ S) ≫ π :=
    (Category.assoc _ _ _).trans
      ((congrArg ((Over.map g).map c ≫ ·) (normalConeFlatCartesianDiagram sq q hq)).trans
        (((Over.map g).map_comp_assoc c _ π).symm.trans
          (congrArg (fun φ => (Over.map g).map φ ≫ π)
            ((congrArg (c ≫ ·)
              ((MorphismProperty.Over.forget _ _ U').map_comp
                i'.normalConeToNormalSheafOver
                ((relativeSpec U').map ((symmetricAlgebra U').map a).op))).trans
              (Category.assoc _ _ _).symm))))
  have hfun : relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj T)
        (((Over.map g).map c ≫ q) ≫ E) =
      (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullback T.hom).map (conormalCartesianMap sq) ≫
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T t :=
    (congrArg (relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal ((Over.map g).obj T))
      hpt).trans
      ((relativeSpecSymmetricAlgebraPullbackHomEquiv_map_comp_relativeSpecSymmetricAlgebraPullbackFst
          g i.conormal (t ≫ S)).trans
        ((congrArg (fun φ => (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
              (Scheme.Modules.pullback T.hom).map (eqToHom e.symm) ≫ φ)
            (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map a T t)).trans
          ((congrArg (fun φ => (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫ φ)
              (((Scheme.Modules.pullback T.hom).map_comp_assoc (eqToHom e.symm) a.hom
                  (relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T t)).symm)).trans
            (congrArg (fun φ => (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫ φ)
              (congrArg (fun ψ => (Scheme.Modules.pullback T.hom).map ψ ≫
                  relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T t) ha)))))
  set u := Scheme.Modules.pullbackObjUnitIso (T.hom ≫ g) with hu_def
  set v := Scheme.Modules.pullbackObjUnitIso T.hom with hv_def
  set p := (Scheme.Modules.pullbackComp T.hom g).inv.app (UnitModule U) with hp_def
  set m := (PB T).map (Scheme.Modules.pullbackObjUnitIso g).hom with hm_def
  have hu : u.inv ≫ p ≫ m = v.inv :=
    (Iso.inv_comp_eq u).2 ((Iso.eq_comp_inv v).2
      ((Category.assoc _ _ _).trans (Scheme.Modules.pullbackObjUnitIso_comp T.hom g)))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hu)).trans
    ((congrArg (· ≫ v.inv) hfun).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))


/-- The flat base change of the graded normal cone is characterized by
compatibility of degree-one restriction with the canonical conormal map. -/
@[blueprint "normal_cone_flat_cartesian_comparison"]
theorem normalConeFlatCartesianComparison
    {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) :
    let C := (Over.mk i.normalConeToBase)
    let C' := (Over.mk i'.normalConeToBase)
    IsIso (conormalCartesianMap sq) ∧
    ∃ q : (Over.map g).obj C' ⟶ C,
      IsPullback q.left C'.hom C.hom g ∧
      ∀ (T : Over U') (c : T ⟶ C'),
        let T₀ := (Over.map g).obj T
        let c₀ := (Over.map g).map c ≫ q
        let z : (PB T₀).obj i.conormal.obj ⟶ (PB T₀).obj (UnitModule U) :=
          relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T₀
              (c₀ ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) ≫
            (Scheme.Modules.pullbackObjUnitIso T₀.hom).inv
        let z' : (PB T).obj i'.conormal.obj ⟶ (PB T).obj (UnitModule U') :=
          relativeSpecSymmetricAlgebraPullbackHomEquiv i'.conormal T
              (c ≫ (MorphismProperty.Over.forget _ _ U').map i'.normalConeToNormalSheafOver) ≫
            (Scheme.Modules.pullbackObjUnitIso T.hom).inv
        z ≫ (Scheme.Modules.pullbackComp T.hom g).inv.app (UnitModule U) ≫
          (PB T).map (Scheme.Modules.pullbackObjUnitIso g).hom =
        (Scheme.Modules.pullbackComp T.hom g).inv.app i.conormal.obj ≫
          (PB T).map (conormalCartesianMap sq) ≫ z' := by
  obtain ⟨hiso, q, hq, hpb⟩ := normalConeFlatCartesianGeometry sq
  exact ⟨hiso, q, hpb, fun T c => normalConeNativeCartesianCompatibility sq q hq T c⟩

end HodgeAtoms.Stack
