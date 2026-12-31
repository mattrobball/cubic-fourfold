module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.pullback.affine
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Units

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso)
open scoped TensorProduct ChangeOfRings MonoidalCategory

namespace HodgeAtoms

universe u

/-- The Stacks affine base-change isomorphism at the structure module sends the canonical
global section of `A^~` to the tensor `1 ⊗ 1`. This is the TauCeti unit computation, carried
out for the Stacks isomorphism. -/
private theorem stacksTildePullbackIso_unit_eq {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') :
    (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) =
      ((pullback (Spec.map (CommRingCat.ofHom φ))).map (tildeSelf (R := CommRingCat.of A)).hom) ≫
        (pullbackObjUnitIso (Spec.map (CommRingCat.ofHom φ))).hom ≫
        (tilde.functor (CommRingCat.of A')).map
          (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom := by
  let j := Spec.map (CommRingCat.ofHom φ)
  apply ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).injective
  conv_rhs =>
    erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  apply (tilde.adjunction.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  ext
  have hε : (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom =
      Functor.LaxMonoidal.ε (ModuleCat.extendScalars φ) :=
    Functor.Monoidal.εIso_hom _
  refine (Stacks.AlgebraicGeometry.AffineBaseChange.tildePullbackIso_unit
    (CommRingCat.ofHom φ) (ModuleCat.of A A) (1 : A)).trans ?_
  rw [hε]
  refine (TauCeti.AlgebraicGeometry.moduleSpecΓFunctor_map_tilde_map
    (Functor.LaxMonoidal.ε (ModuleCat.extendScalars φ))
    (1 : A') |>.trans
    (congrArg (tilde.toTildeΓNatIso.hom.app _)
      (ModuleCat.extendScalars_ε_apply φ (1 : A')))).symm.trans ?_
  have h : (Scheme.ΓSpecIso (CommRingCat.of A')).inv 1 =
      (Spec.map (CommRingCat.ofHom φ)).app ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv 1) := by
    rw [map_one, map_one, map_one]
    rfl
  exact congrArg (fun x : Γ(Spec (CommRingCat.of A'), ⊤) =>
    (tilde.map (R := CommRingCat.of A')
      (Functor.LaxMonoidal.ε (ModuleCat.extendScalars φ))).val.app (.op ⊤) x) h

/-- The Stacks affine base-change isomorphism at the structure module, composed with the
structure-sheaf map, collapses to the two-step pullback identification. -/
private theorem stacksTildePullbackIso_self_comp {A A' : Type u} [CommRing A] [CommRing A']
    (φ : A →+* A') :
    (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) ≫
      (tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) =
    ((pullback (Spec.map (CommRingCat.ofHom φ))).map
        (tildeSelf (R := CommRingCat.of A)).hom) ≫
      (pullbackObjUnitIso (Spec.map (CommRingCat.ofHom φ))).hom := by
  let j := Spec.map (CommRingCat.ofHom φ)
  let F' := tilde.functor (CommRingCat.of A')
  let a := (pullback j).map (tildeSelf (R := CommRingCat.of A)).hom
  let b := (pullbackObjUnitIso j).hom
  let c := F'.map (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom
  let d := F'.map (extendScalarsUnitMap φ)
  have key : ∀ w : A', extendScalarsUnitMap φ
      ((Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom w) = w := by
    intro w
    calc extendScalarsUnitMap φ
          ((Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom w)
        = extendScalarsUnitMap φ
            ((Functor.LaxMonoidal.ε (ModuleCat.extendScalars φ)) w) := by
          rw [Functor.Monoidal.εIso_hom]
      _ = extendScalarsUnitMap φ (w ⊗ₜ[A, φ] 1) := by
          rw [ModuleCat.extendScalars_ε_apply]
          rfl
      _ = w * φ 1 := extendScalarsUnitMap_tmul φ w 1
      _ = w := by rw [map_one, mul_one]
  have hmod : (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom ≫
      extendScalarsUnitMap φ = 𝟙 (𝟙_ (ModuleCat A')) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    show extendScalarsUnitMap φ
      ((Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom w) = w
    exact key w
  have hcalc : F'.map (Functor.Monoidal.εIso (ModuleCat.extendScalars φ)).hom ≫
      F'.map (extendScalarsUnitMap φ) = 𝟙 _ := by
    rw [← Functor.map_comp, hmod, F'.map_id]
  have h1 : (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) ≫ d =
      (a ≫ (b ≫ c)) ≫ d :=
    congrArg (fun k => k ≫ d) (stacksTildePullbackIso_unit_eq φ)
  refine h1.trans ?_
  refine (Category.assoc a (b ≫ c) d).trans ?_
  refine (congrArg (fun k => a ≫ k) (Category.assoc b c d)).trans ?_
  refine (congrArg (fun k => a ≫ (b ≫ k)) hcalc).trans ?_
  refine (congrArg (fun k => a ≫ k) (Category.comp_id b)).trans ?_
  rfl

/-- The first ordered-conormal equation is compatible with affine base change. -/
theorem orderedConormal_first_pullback
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (I : Ideal A) (I' : Ideal A')
    (β : (ModuleCat.extendScalars φ).obj (ModuleCat.of A I) ≅ ModuleCat.of A' I')
    (hβ : β.hom ≫ ModuleCat.ofHom (Submodule.subtype I') =
      (ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
        extendScalarsUnitMap φ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A I))
    (hfirst : eI.hom ≫ (tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (Submodule.subtype I)) ≫
        (tildeSelf (R := CommRingCat.of A)).hom =
      (pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom) :
    let j := Spec.map (CommRingCat.ofHom φ)
    let eI' : (pullback (j ≫ a)).obj i.ker.sheaf ≅ tilde (ModuleCat.of A' I') :=
      ((pullbackComp j a).app i.ker.sheaf).symm ≪≫
        (pullback j).mapIso eI ≪≫
        (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
          (CommRingCat.ofHom φ)).app (ModuleCat.of A I) ≪≫
        (tilde.functor (CommRingCat.of A')).mapIso β
    eI'.hom ≫ (tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (Submodule.subtype I')) ≫
        (tildeSelf (R := CommRingCat.of A')).hom =
      (pullback (j ≫ a)).map i.ker.sheafι ≫
        (pullbackObjUnitIso (j ≫ a)).hom := by
  intro j eI'
  have hE : eI'.hom =
      ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
        ((pullback j).map eI.hom ≫
          ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
            (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A I) ≫
          (tilde.functor (CommRingCat.of A')).map β.hom)) := by
    show (((pullbackComp j a).app i.ker.sheaf).symm ≪≫
        (pullback j).mapIso eI ≪≫
        (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
          (CommRingCat.ofHom φ)).app (ModuleCat.of A I) ≪≫
        (tilde.functor (CommRingCat.of A')).mapIso β).hom = _
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rfl
  have s_β : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A') ⟶ Q),
      (tilde.functor (CommRingCat.of A')).map β.hom ≫
        ((tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (Submodule.subtype I')) ≫ z) =
      (tilde.functor (CommRingCat.of A')).map
        ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
          extendScalarsUnitMap φ) ≫ z := by
    intro _ z
    rw [← Category.assoc,
      (Functor.map_comp _ _ _).symm.trans (congrArg _ hβ)]
  have s_ES : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A') ⟶ Q),
      (tilde.functor (CommRingCat.of A')).map
        ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
          extendScalarsUnitMap φ) ≫ z =
      (tilde.functor (CommRingCat.of A')).map
        ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I))) ≫
      (tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫ z := by
    intro _ z
    rw [Functor.map_comp]
    exact Category.assoc _ _ _
  have s_tpi : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (tilde.functor (CommRingCat.of A')).obj
          ((ModuleCat.extendScalars φ).obj (ModuleCat.of A A)) ⟶ Q),
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A I) ≫
        ((tilde.functor (CommRingCat.of A')).map
          ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I))) ≫ z) =
      (pullback j).map ((tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (Submodule.subtype I))) ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
          (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) ≫ z) := by
    intro _ z
    rw [← Category.assoc]
    have hnat := ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
      (CommRingCat.ofHom φ)).hom.naturality (ModuleCat.ofHom (Submodule.subtype I))).symm
    exact (congrArg (fun t => t ≫ z) hnat).trans (Category.assoc _ _ _)
  have s_self : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A') ⟶ Q),
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) ≫
        ((tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫ z) =
      (pullback j).map (tildeSelf (R := CommRingCat.of A)).hom ≫
        ((pullbackObjUnitIso j).hom ≫ z) := by
    intro _ z
    rw [← Category.assoc, stacksTildePullbackIso_self_comp φ]
    exact Category.assoc _ _ _
  have h₁ : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (pullback j).obj ((tilde.functor (CommRingCat.of A)).obj (ModuleCat.of A A)) ⟶ Q),
      (pullback j).map eI.hom ≫
        ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (Submodule.subtype I))) ≫ z) =
      (pullback j).map (eI.hom ≫ (tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (Submodule.subtype I))) ≫ z := by
    intro _ z
    rw [← Category.assoc]
    exact congrArg (fun t => t ≫ z) (Functor.map_comp _ _ _).symm
  have h₂ : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (pullback j).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) ⟶ Q),
      (pullback j).map (eI.hom ≫ (tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (Submodule.subtype I))) ≫
        ((pullback j).map (tildeSelf (R := CommRingCat.of A)).hom ≫ z) =
      (pullback j).map (eI.hom ≫ (tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (Submodule.subtype I)) ≫
          (tildeSelf (R := CommRingCat.of A)).hom) ≫ z := by
    intro _ z
    rw [← Category.assoc]
    exact (congrArg (fun t => t ≫ z) (Functor.map_comp _ _ _).symm).trans
      (congrArg (fun t => (pullback j).map t ≫ z) (Category.assoc _ _ _))
  have h₃ : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (pullback j).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) ⟶ Q),
      (pullback j).map ((pullback a).map i.ker.sheafι ≫
          (pullbackObjUnitIso a).hom) ≫ z =
      (pullback j).map ((pullback a).map i.ker.sheafι) ≫
        ((pullback j).map ((pullbackObjUnitIso a).hom) ≫ z) := by
    intro _ z
    exact (congrArg (fun t => t ≫ z) (Functor.map_comp _ _ _)).trans
      (Category.assoc _ _ _)
  have s_natα : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (pullback j).obj
          ((pullback a).obj (SheafOfModules.unit P.ringCatSheaf)) ⟶ Q),
      (pullback j).map ((pullback a).map i.ker.sheafι) ≫ z =
      (pullbackComp j a).hom.app i.ker.sheaf ≫
        ((pullback (j ≫ a)).map i.ker.sheafι ≫
          ((pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫ z)) := by
    intro _ z
    have hInv : (pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
        (pullbackComp j a).hom.app (SheafOfModules.unit P.ringCatSheaf) = 𝟙 _ := by
      have htr := congrArg (fun η : (pullback (j ≫ a) ⟶ pullback (j ≫ a)) =>
          η.app (SheafOfModules.unit P.ringCatSheaf)) (Iso.inv_hom_id (pullbackComp j a))
      change (pullbackComp j a).inv.app _ ≫ (pullbackComp j a).hom.app _ = 𝟙 _
      exact htr
    have hInv₂ : (pullbackComp j a).hom.app (SheafOfModules.unit P.ringCatSheaf) ≫
        (pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) = 𝟙 _ := by
      have htr := congrArg (fun η : (pullback a ⋙ pullback j ⟶ pullback a ⋙ pullback j) =>
          η.app (SheafOfModules.unit P.ringCatSheaf)) (Iso.hom_inv_id (pullbackComp j a))
      change (pullbackComp j a).hom.app _ ≫ (pullbackComp j a).inv.app _ = 𝟙 _
      exact htr
    have h : (pullback j).map ((pullback a).map i.ker.sheafι) ≫
            (pullbackComp j a).hom.app (SheafOfModules.unit P.ringCatSheaf) =
          (pullbackComp j a).hom.app i.ker.sheaf ≫
            (pullback (j ≫ a)).map i.ker.sheafι :=
      (pullbackComp j a).hom.naturality i.ker.sheafι
    have hs : (pullback j).map ((pullback a).map i.ker.sheafι) =
        (pullbackComp j a).hom.app i.ker.sheaf ≫
          (pullback (j ≫ a)).map i.ker.sheafι ≫
            (pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) := by
      calc (pullback j).map ((pullback a).map i.ker.sheafι)
          = (pullback j).map ((pullback a).map i.ker.sheafι) ≫
              ((pullbackComp j a).hom.app (SheafOfModules.unit P.ringCatSheaf) ≫
                (pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf)) := by
            rw [hInv₂]
            exact (Category.comp_id _).symm
        _ = ((pullback j).map ((pullback a).map i.ker.sheafι) ≫
                (pullbackComp j a).hom.app (SheafOfModules.unit P.ringCatSheaf)) ≫
              (pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) := by
            exact (Category.assoc _ _ _).symm
        _ = ((pullbackComp j a).hom.app i.ker.sheaf ≫
                (pullback (j ≫ a)).map i.ker.sheafι) ≫
              (pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) := by
            rw [h]
        _ = (pullbackComp j a).hom.app i.ker.sheaf ≫
              (pullback (j ≫ a)).map i.ker.sheafι ≫
                (pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) := by
            rw [Category.assoc]
    rw [hs]
    exact Category.assoc _ _ _
  have hcancel : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (pullback (j ≫ a)).obj (Scheme.Hom.ker i).sheaf ⟶ Q),
      ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
        ((pullbackComp j a).hom.app i.ker.sheaf ≫ z) = z := by
    intro _ z
    rw [← Category.assoc]
    have hii : (pullbackComp j a).inv.app i.ker.sheaf ≫
        (pullbackComp j a).hom.app i.ker.sheaf = 𝟙 _ := by
      have htr := congrArg (fun η : (pullback (j ≫ a) ⟶ pullback (j ≫ a)) =>
          η.app i.ker.sheaf) (Iso.inv_hom_id (pullbackComp j a))
      change (pullbackComp j a).inv.app _ ≫ (pullbackComp j a).hom.app _ = 𝟙 _
      exact htr
    change ((pullbackComp j a).inv.app i.ker.sheaf ≫
        (pullbackComp j a).hom.app i.ker.sheaf) ≫ z = z
    exact (congrArg (fun t => t ≫ z) hii).trans (Category.id_comp z)
  have s_poi : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A') ⟶ Q),
      ((pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf)) ≫
        ((pullback j).map ((pullbackObjUnitIso a).hom) ≫
          ((pullbackObjUnitIso j).hom ≫ z)) =
      (pullbackObjUnitIso (j ≫ a)).hom ≫ z := by
    intro _ z
    exact ((Category.assoc _ _ _).symm).trans (((Category.assoc _ _ _).symm).trans
      (congrArg (fun t => t ≫ z) (Scheme.Modules.pullbackObjUnitIso_comp j a)))
  refine (congrArg (fun t => t ≫ ((tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (Submodule.subtype I')) ≫
        (tildeSelf (R := CommRingCat.of A')).hom)) hE).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫ k)
    (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
    ((pullback j).map eI.hom ≫ k)) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
    ((pullback j).map eI.hom ≫
      ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A I) ≫ k)))
    (s_β (tildeSelf (R := CommRingCat.of A')).hom)).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
    ((pullback j).map eI.hom ≫
      ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A I) ≫ k)))
    (s_ES (tildeSelf (R := CommRingCat.of A')).hom)).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
    ((pullback j).map eI.hom ≫ k))
    (s_tpi ((tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫
      (tildeSelf (R := CommRingCat.of A')).hom))).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
    ((pullback j).map eI.hom ≫
      ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (Submodule.subtype I))) ≫ k)))
    (s_self (tildeSelf (R := CommRingCat.of A')).hom)).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫ k)
    (h₁ ((pullback j).map (tildeSelf (R := CommRingCat.of A)).hom ≫
      ((pullbackObjUnitIso j).hom ≫ (tildeSelf (R := CommRingCat.of A')).hom)))).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫ k)
    (h₂ ((pullbackObjUnitIso j).hom ≫ (tildeSelf (R := CommRingCat.of A')).hom))).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫
    ((pullback j).map k ≫ ((pullbackObjUnitIso j).hom ≫
      (tildeSelf (R := CommRingCat.of A')).hom))) hfirst).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫ k)
    (h₃ ((pullbackObjUnitIso j).hom ≫ (tildeSelf (R := CommRingCat.of A')).hom))).trans ?_
  refine (congrArg (fun k => ((pullbackComp j a).app i.ker.sheaf).symm.hom ≫ k)
    (s_natα ((pullback j).map ((pullbackObjUnitIso a).hom) ≫
      ((pullbackObjUnitIso j).hom ≫ (tildeSelf (R := CommRingCat.of A')).hom)))).trans ?_
  refine (hcancel ((pullback (j ≫ a)).map i.ker.sheafι ≫
    ((pullbackComp j a).inv.app (SheafOfModules.unit P.ringCatSheaf) ≫
      ((pullback j).map ((pullbackObjUnitIso a).hom) ≫
        ((pullbackObjUnitIso j).hom ≫ (tildeSelf (R := CommRingCat.of A')).hom))))).trans ?_
  refine (congrArg (fun k => (pullback (j ≫ a)).map i.ker.sheafι ≫ k)
    (s_poi (tildeSelf (R := CommRingCat.of A')).hom)).trans ?_
  exact congrArg (fun k => (pullback (j ≫ a)).map i.ker.sheafι ≫ k)
    (show (pullbackObjUnitIso (j ≫ a)).hom ≫ (tildeSelf (R := CommRingCat.of A')).hom =
        (pullbackObjUnitIso (j ≫ a)).hom from by
      show (pullbackObjUnitIso (j ≫ a)).hom ≫ 𝟙 _ = _
      exact Category.comp_id _)

/-- The section of the pulled-back ideal sheaf given by an element of the ideal pulls back. -/
theorem mk_pullback_restrict
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (I : Ideal A) (I' : Ideal A')
    (β : (ModuleCat.extendScalars φ).obj (ModuleCat.of A I) ≅ ModuleCat.of A' I')
    (hβ : β.hom ≫ ModuleCat.ofHom (Submodule.subtype I') =
      (ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
        extendScalarsUnitMap φ)
    (a : Spec (CommRingCat.of A) ⟶ P) [IsOpenImmersion a]
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A I))
    (x : I) (x' : I') (hx' : (x' : A') = φ x.1) :
    let j := Spec.map (CommRingCat.ofHom φ)
    let eI' : (pullback (j ≫ a)).obj i.ker.sheaf ≅ tilde (ModuleCat.of A' I') :=
      ((pullbackComp j a).app i.ker.sheaf).symm ≪≫
        (pullback j).mapIso eI ≪≫
        (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
          (CommRingCat.ofHom φ)).app (ModuleCat.of A I) ≪≫
        (tilde.functor (CommRingCat.of A')).mapIso β
    let mk : SheafOfModules.unit (Spec (CommRingCat.of A)).ringCatSheaf ⟶
        (pullback a).obj i.ker.sheaf :=
      (tildeSelf (R := CommRingCat.of A)).inv ≫
        (tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x)) ≫ eI.inv
    let mk' : SheafOfModules.unit (Spec (CommRingCat.of A')).ringCatSheaf ⟶
        (pullback (j ≫ a)).obj i.ker.sheaf :=
      (tildeSelf (R := CommRingCat.of A')).inv ≫
        (tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x')) ≫ eI'.inv
    mk' = (pullbackObjUnitIso j).inv ≫ (pullback j).map mk ≫
      (pullbackComp j a).hom.app i.ker.sheaf := by
  intro j eI' mk mk'
  have hE : eI'.hom = (pullbackComp j a).inv.app i.ker.sheaf ≫
      ((pullback j).map eI.hom ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
          (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A I) ≫
        (tilde.functor (CommRingCat.of A')).map β.hom)) := by
    show (((pullbackComp j a).app i.ker.sheaf).symm ≪≫
        (pullback j).mapIso eI ≪≫
        (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
          (CommRingCat.ofHom φ)).app (ModuleCat.of A I) ≪≫
        (tilde.functor (CommRingCat.of A')).mapIso β).hom = _
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    rfl
  have hβ' : ∀ (w : (ModuleCat.extendScalars φ).obj (ModuleCat.of A I)),
      (Submodule.subtype I') (β.hom w) =
        extendScalarsUnitMap φ
          ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) w) := by
    intro w
    have h := congrArg (fun k => k w) hβ
    rw [show ((β.hom ≫ ModuleCat.ofHom (Submodule.subtype I')) w) =
        (Submodule.subtype I') (β.hom w) from rfl,
      show (((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) ≫
          extendScalarsUnitMap φ) w) =
        extendScalarsUnitMap φ
          ((ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I)) w)
        from rfl] at h
    exact h
  have hM : (ModuleCat.extendScalars φ).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x)) ≫ β.hom =
      extendScalarsUnitMap φ ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x') := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a' a =>
        set b : A' := a' with hb
        show β.hom (b ⊗ₜ[A, φ] (a • x)) =
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))
            (extendScalarsUnitMap φ (b ⊗ₜ[A, φ] a))
        rw [show extendScalarsUnitMap φ (b ⊗ₜ[A, φ] a) = b * φ a
            from extendScalarsUnitMap_tmul φ b a,
          ModuleCat.ofHom_apply, LinearMap.toSpanSingleton_apply]
        apply Subtype.ext
        show (Submodule.subtype I') (β.hom (b ⊗ₜ[A, φ] (a • x))) =
          (Submodule.subtype I') ((b * φ a) • x')
        have hux : (Submodule.subtype I) (a • x) = a * x.1 := rfl
        have hrhs : (Submodule.subtype I') ((b * φ a) • x') = (b * φ a) * φ x.1 := by
          show (b * φ a) * x'.1 = (b * φ a) * φ x.1
          rw [hx']
        rw [hrhs]
        have e1 := hβ' (b ⊗ₜ[A, φ] (a • x))
        rw [e1]
        have e2 : (ModuleCat.extendScalars φ).map (ModuleCat.ofHom (Submodule.subtype I))
            (b ⊗ₜ[A, φ] (a • x)) = b ⊗ₜ[A, φ] (a * x.1) := by
          rw [show (a * x.1) = (Submodule.subtype I) (a • x) from hux.symm]
          exact ModuleCat.ExtendScalars.map_tmul φ (ModuleCat.ofHom (Submodule.subtype I)) b (a • x)
        rw [e2]
        exact Eq.trans (extendScalarsUnitMap_tmul φ b (a * x.1)) (by
          show b * φ (a * x.1) = (b * φ a) * φ x.1
          rw [map_mul φ a x.1, ← mul_assoc])
    | add z₁ z₂ h₁ h₂ =>
        have L1 := map_add (f := ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x)) ≫ β.hom)) (x := z₁) (y := z₂)
        have L2 := map_add (f := ModuleCat.Hom.hom (extendScalarsUnitMap φ ≫
            ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))) (x := z₁) (y := z₂)
        exact L1.trans ((congrArg₂ (· + ·) h₁ h₂).trans L2.symm)
  have hHi : (pullbackComp j a).hom.app i.ker.sheaf ≫
      (pullbackComp j a).inv.app i.ker.sheaf =
        𝟙 ((pullback j).obj ((pullback a).obj i.ker.sheaf)) := by
    have htr := congrArg (fun η : (pullback a ⋙ pullback j ⟶ pullback a ⋙ pullback j) =>
        η.app i.ker.sheaf) (Iso.hom_inv_id (pullbackComp j a))
    change (pullbackComp j a).hom.app i.ker.sheaf ≫
        (pullbackComp j a).inv.app i.ker.sheaf = 𝟙 _
    exact htr
  have hmerge : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (pullback j).obj (tilde (ModuleCat.of A I)) ⟶ Q),
      (pullback j).map mk ≫ ((pullback j).map eI.hom ≫ z) =
      (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
        ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ z) := by
    intro _ z
    have hmk : mk = (tildeSelf (R := CommRingCat.of A)).inv ≫
        (((tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ eI.inv) := rfl
    rw [hmk]
    have mc1 := (pullback j).map_comp (tildeSelf (R := CommRingCat.of A)).inv
      (((tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ eI.inv)
    have mc2 := (pullback j).map_comp
      ((tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) eI.inv
    have hMapM : (pullback j).map ((tildeSelf (R := CommRingCat.of A)).inv ≫
          (((tilde.functor (CommRingCat.of A)).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ eI.inv)) =
        (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
          ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ (pullback j).map eI.inv) :=
      mc1.trans
        (congrArg (fun t => (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫ t) mc2)
    have mc3 : (pullback j).map eI.inv ≫ (pullback j).map eI.hom =
        𝟙 ((pullback j).obj (tilde (ModuleCat.of A I))) := by
      rw [← (pullback j).map_comp eI.inv eI.hom]
      have hinv : eI.inv ≫ eI.hom = 𝟙 _ := Iso.inv_hom_id eI
      rw [hinv]
      exact (pullback j).map_id _
    have REST : ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
          ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ (pullback j).map eI.inv)) ≫
          ((pullback j).map eI.hom ≫ z) =
        (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
          ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ z) :=
      calc ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
            ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
              (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ (pullback j).map eI.inv)) ≫
            ((pullback j).map eI.hom ≫ z)
          = (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              (((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
                (pullback j).map eI.inv) ≫ ((pullback j).map eI.hom ≫ z)) :=
            Category.assoc _ _ _
        _ = (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
                ((pullback j).map eI.inv ≫ ((pullback j).map eI.hom ≫ z))) :=
            congrArg (fun t => (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫ t)
              (Category.assoc _ _ _)
        _ = (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
                (((pullback j).map eI.inv ≫ (pullback j).map eI.hom) ≫ z)) :=
            congrArg (fun t => (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ t))
              (Category.assoc _ _ _).symm
        _ = (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
                (𝟙 _ ≫ z)) :=
            congrArg (fun t => (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ (t ≫ z))) mc3
        _ = (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ z) :=
            congrArg (fun t => (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
              ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
                (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ t))
              (Category.id_comp z)
    exact (congrArg (fun t => t ≫ ((pullback j).map eI.hom ≫ z)) hMapM).trans REST
  have hnatf : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (tilde.functor (CommRingCat.of A')).obj
          ((ModuleCat.extendScalars φ).obj (ModuleCat.of A I)) ⟶ Q),
      (pullback j).map ((tilde.functor (CommRingCat.of A)).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
          (ModuleCat.of A I) ≫ z) =
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
          (ModuleCat.of A A) ≫
        ((tilde.functor (CommRingCat.of A')).map
          ((ModuleCat.extendScalars φ).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫ z) := by
    intro _ z
    have hnat2 : (pullback (Spec.map (CommRingCat.ofHom φ))).map
          ((tilde.functor (CommRingCat.of A)).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
        (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
          (ModuleCat.of A I) =
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
          (ModuleCat.of A A) ≫
        (tilde.functor (CommRingCat.of A')).map
          ((ModuleCat.extendScalars φ).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) := by
      have h := (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.naturality
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))
      rw [Functor.comp_map, Functor.comp_map] at h
      exact h
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ z) hnat2).trans
        (Category.assoc _ _ _))
  have s_obs : ∀ {Q : (Spec (CommRingCat.of A')).Modules}
      (z : (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A') ⟶ Q),
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
        (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A A) ≫
        ((tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫ z) =
      (pullback j).map (tildeSelf (R := CommRingCat.of A)).hom ≫
        ((pullbackObjUnitIso j).hom ≫ z) := by
    intro _ z
    rw [← Category.assoc, stacksTildePullbackIso_self_comp φ]
    exact Category.assoc _ _ _
  have hmk' : mk' ≫ eI'.hom = (tilde.functor (CommRingCat.of A')).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x')) := by
    have hmk'val : mk' = 𝟙 _ ≫
        (((tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))) ≫ eI'.inv) := rfl
    rw [hmk'val]
    have s1 := Category.assoc (𝟙 ((tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A')))
      (((tilde.functor (CommRingCat.of A')).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))) ≫ eI'.inv) eI'.hom
    have s2 := Category.assoc ((tilde.functor (CommRingCat.of A')).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))) eI'.inv eI'.hom
    have hi := Iso.inv_hom_id eI'
    have ci := Category.comp_id ((tilde.functor (CommRingCat.of A')).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x')))
    exact s1.trans ((congrArg (fun t =>
        𝟙 ((tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A')) ≫ t) s2).trans
      ((congrArg (fun t => 𝟙 ((tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A')) ≫
        ((tilde.functor (CommRingCat.of A')).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x')) ≫ t)) hi).trans
        ((congrArg (fun t => 𝟙 ((tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A')) ≫
          t) ci).trans (Category.id_comp _))))
  have hstep1 : ((pullbackObjUnitIso j).inv ≫ (pullback j).map mk ≫
        (pullbackComp j a).hom.app i.ker.sheaf) ≫ eI'.hom =
      (pullbackObjUnitIso j).inv ≫ ((pullback j).map mk ≫
        ((pullback j).map eI.hom ≫
          ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
              (ModuleCat.of A I) ≫
            (tilde.functor (CommRingCat.of A')).map β.hom))) := by
    rw [hE]
    have s1 := Category.assoc ((pullbackObjUnitIso j).inv ≫
        ((pullback j).map mk ≫ (pullbackComp j a).hom.app i.ker.sheaf))
      ((pullbackComp j a).inv.app i.ker.sheaf)
      ((pullback j).map eI.hom ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A I) ≫
          (tilde.functor (CommRingCat.of A')).map β.hom))
    have s2 := Category.assoc ((pullback j).map mk)
      ((pullbackComp j a).hom.app i.ker.sheaf)
      ((pullbackComp j a).inv.app i.ker.sheaf ≫
        ((pullback j).map eI.hom ≫
          ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
              (ModuleCat.of A I) ≫
            (tilde.functor (CommRingCat.of A')).map β.hom)))
    have s3 := (Category.assoc ((pullbackComp j a).hom.app i.ker.sheaf)
      ((pullbackComp j a).inv.app i.ker.sheaf)
      ((pullback j).map eI.hom ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A I) ≫
          (tilde.functor (CommRingCat.of A')).map β.hom))).symm
    exact s1.trans ((congrArg (fun t => (pullbackObjUnitIso j).inv ≫ t) s2).trans
      ((congrArg (fun t => (pullbackObjUnitIso j).inv ≫
        ((pullback j).map mk ≫ t)) s3).trans
      ((congrArg (fun t => (pullbackObjUnitIso j).inv ≫
        ((pullback j).map mk ≫ (t ≫
          ((pullback j).map eI.hom ≫
            ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
                (ModuleCat.of A I) ≫
              (tilde.functor (CommRingCat.of A')).map β.hom))))) hHi).trans
      (congrArg (fun t => (pullbackObjUnitIso j).inv ≫ ((pullback j).map mk ≫ t))
        (Category.id_comp _)))))
  have hstep2 : (pullbackObjUnitIso j).inv ≫ ((pullback j).map mk ≫
        ((pullback j).map eI.hom ≫
          ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
              (ModuleCat.of A I) ≫
            (tilde.functor (CommRingCat.of A')).map β.hom))) =
      (pullbackObjUnitIso j).inv ≫ ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
        ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A I) ≫
          (tilde.functor (CommRingCat.of A')).map β.hom))) :=
    congrArg (fun w => (pullbackObjUnitIso j).inv ≫ w)
      (hmerge ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso
          (CommRingCat.ofHom φ)).hom.app (ModuleCat.of A I) ≫
        (tilde.functor (CommRingCat.of A')).map β.hom))
  have hstep3 : (pullbackObjUnitIso j).inv ≫ ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
        ((pullback j).map ((tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A I) ≫
          (tilde.functor (CommRingCat.of A')).map β.hom))) =
      (pullbackObjUnitIso j).inv ≫ ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A A) ≫
        ((tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫
          (tilde.functor (CommRingCat.of A')).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))))) := by
    have hinner : (pullback j).map ((tilde.functor (CommRingCat.of A)).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A I) ≫
          (tilde.functor (CommRingCat.of A')).map β.hom) =
      (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
          (ModuleCat.of A A) ≫
        ((tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫
          (tilde.functor (CommRingCat.of A')).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))) := by
      refine (hnatf (z := (tilde.functor (CommRingCat.of A')).map β.hom)).trans ?_
      rw [← Functor.map_comp (tilde.functor (CommRingCat.of A'))
          ((ModuleCat.extendScalars φ).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A I x))) β.hom,
        hM, Functor.map_comp (tilde.functor (CommRingCat.of A'))
          (extendScalarsUnitMap φ)
          (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))]
    exact congrArg (fun w => (pullbackObjUnitIso j).inv ≫
      ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫ w)) hinner
  have hstep4 : (pullbackObjUnitIso j).inv ≫ ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
        ((Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A A) ≫
        ((tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫
          (tilde.functor (CommRingCat.of A')).map
            (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))))) =
      (tilde.functor (CommRingCat.of A')).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x')) := by
    let X : (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' A') ⟶
        (tilde.functor (CommRingCat.of A')).obj (ModuleCat.of A' I') :=
      (tilde.functor (CommRingCat.of A')).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton A' I' x'))
    have hinner4 :
        (Stacks.AlgebraicGeometry.SectionsColimit.tildePullbackIso (CommRingCat.ofHom φ)).hom.app
            (ModuleCat.of A A) ≫
          ((tilde.functor (CommRingCat.of A')).map (extendScalarsUnitMap φ) ≫ X) =
        (pullback j).map (tildeSelf (R := CommRingCat.of A)).hom ≫
          ((pullbackObjUnitIso j).hom ≫ X) :=
      s_obs X
    have hpon : (pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫
        (pullback j).map (tildeSelf (R := CommRingCat.of A)).hom = 𝟙 _ := by
      rw [← Functor.map_comp (pullback j) (tildeSelf (R := CommRingCat.of A)).inv
        (tildeSelf (R := CommRingCat.of A)).hom]
      rw [Iso.inv_hom_id (tildeSelf (R := CommRingCat.of A))]
      exact (pullback j).map_id _
    have s1 := congrArg (fun z => (pullbackObjUnitIso j).inv ≫
      ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv ≫ z)) hinner4
    have s2 := congrArg (fun z => (pullbackObjUnitIso j).inv ≫ z)
      (Category.assoc ((pullback j).map (tildeSelf (R := CommRingCat.of A)).inv)
        ((pullback j).map (tildeSelf (R := CommRingCat.of A)).hom)
        ((pullbackObjUnitIso j).hom ≫ X)).symm
    have s3 := congrArg (fun t => (pullbackObjUnitIso j).inv ≫ (t ≫
      ((pullbackObjUnitIso j).hom ≫ X))) hpon
    have s4 := congrArg (fun z => (pullbackObjUnitIso j).inv ≫ z)
      (Category.id_comp ((pullbackObjUnitIso j).hom ≫ X))
    have s5 := (Category.assoc (pullbackObjUnitIso j).inv
      (pullbackObjUnitIso j).hom X).symm
    have s6 : ((pullbackObjUnitIso j).inv ≫ (pullbackObjUnitIso j).hom) ≫ X = X := by
      rw [Iso.inv_hom_id (pullbackObjUnitIso j)]
      exact Category.id_comp X
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
  have key : mk' ≫ eI'.hom =
      ((pullbackObjUnitIso j).inv ≫ (pullback j).map mk ≫
        (pullbackComp j a).hom.app i.ker.sheaf) ≫ eI'.hom :=
    hmk'.trans (hstep1.trans (hstep2.trans (hstep3.trans hstep4))).symm
  have t0 : mk' = mk' ≫ 𝟙 ((pullback (j ≫ a)).obj i.ker.sheaf) :=
    (Category.comp_id _).symm
  have t1 := congrArg (fun t => mk' ≫ t) (Iso.hom_inv_id eI').symm
  have t2 := (Category.assoc mk' eI'.hom eI'.inv).symm
  have t3 := congrArg (fun t => t ≫ eI'.inv) key
  have t4 := Category.assoc ((pullbackObjUnitIso j).inv ≫ (pullback j).map mk ≫
    (pullbackComp j a).hom.app i.ker.sheaf) eI'.hom eI'.inv
  have t5 := congrArg (fun t => ((pullbackObjUnitIso j).inv ≫ (pullback j).map mk ≫
    (pullbackComp j a).hom.app i.ker.sheaf) ≫ t) (Iso.hom_inv_id eI')
  have t6 := Category.comp_id ((pullbackObjUnitIso j).inv ≫ (pullback j).map mk ≫
    (pullbackComp j a).hom.app i.ker.sheaf)
  exact t0.trans (t1.trans (t2.trans (t3.trans (t4.trans (t5.trans t6)))))
end HodgeAtoms
