module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.IsMonoidalW
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite TopologicalSpace

universe u

/-- Pullback of the sheaf tensor product is canonically the tensor product of the pullbacks;
the canonical isomorphism sends the pullback of an elementary global tensor to the tensor of
its pullback sections. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor»
    {X Y : Scheme.{u}} (g : Y ⟶ X) (F G : X.Modules) :
    ∃ θ : (Scheme.Modules.pullback g).obj
        («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G).1 ≅
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y
        ((Scheme.Modules.pullback g).obj F) ((Scheme.Modules.pullback g).obj G)).1,
      ∀ (s : Γ(F, ⊤)) (t : Γ(G, ⊤)),
        θ.hom.app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
                («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G).1).app ⊤
              ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G).2 ⊤ s t)) =
          («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y
            ((Scheme.Modules.pullback g).obj F) ((Scheme.Modules.pullback g).obj G)).2 ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s)
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app G).app ⊤ t) := by
  classical
  let P : PresheafOfModules (X.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) :=
    (show PresheafOfModules (X.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from F.val) ⊗
      (show PresheafOfModules (X.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from G.val)
  let FY := (Scheme.Modules.pullback g).obj F
  let GY := (Scheme.Modules.pullback g).obj G
  let Q : PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) :=
    (show PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from FY.val) ⊗
      (show PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) from GY.val)
  let Sx := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let Sy := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
  let ηX := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit
  let ηY := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit
  let A := Scheme.Modules.pullbackPushforwardAdjunction g
  let adjp := @PresheafOfModules.pullbackPushforwardAdjunction.{u} _ _ _ _ (Opens.map g.base)
    (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)
    (X.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)
    (Functor.whiskerRight g.c (CategoryTheory.forget₂ CommRingCat RingCat) ≫
      (CategoryTheory.Functor.associator _ _ _).hom)
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let Ppull := @PresheafOfModules.pullback.{u} _ _ _ _ (Opens.map g.base)
    (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)
    (X.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)
    (Functor.whiskerRight g.c (CategoryTheory.forget₂ CommRingCat RingCat) ≫
      (CategoryTheory.Functor.associator _ _ _).hom)
    (PresheafOfModules.instIsRightAdjointPushforward _)
  let PF := Ppull.obj F.val
  let PG := Ppull.obj G.val
  obtain ⟨θp, hθp⟩ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_tensor.presheaf_pullback_tensor» g F.val G.val
  have : (PresheafOfModules.pushforward g.toRingCatSheafHom.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  /- Both module tensors are, by Tau Ceti's `tensorProduct_val`, the sheafified sectionwise
  tensor products. -/
  have hXe : Sx.obj P = («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G).1 := by
    show Sx.obj P = TauCeti.SheafOfModules.tensorProduct X.sheaf F G
    have e := TauCeti.SheafOfModules.tensorProduct_val X.sheaf F G
    revert e
    generalize TauCeti.SheafOfModules.tensorProduct X.sheaf F G = T
    obtain ⟨_, _⟩ := T
    intro e
    cases e
    rfl
  have hYe : Sy.obj Q = («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y FY GY).1 := by
    show Sy.obj Q = TauCeti.SheafOfModules.tensorProduct Y.sheaf FY GY
    have e := TauCeti.SheafOfModules.tensorProduct_val Y.sheaf FY GY
    revert e
    generalize TauCeti.SheafOfModules.tensorProduct Y.sheaf FY GY = T
    obtain ⟨_, _⟩ := T
    intro e
    cases e
    rfl
  let iF : @Iso (PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)) _
      (Sy.obj PF).val FY.val := (SheafOfModules.forget Y.ringCatSheaf).mapIso
    ((SheafOfModules.pullbackIso g.toRingCatSheafHom).app F).symm
  let iG : @Iso (PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)) _
      (Sy.obj PG).val GY.val := (SheafOfModules.forget Y.ringCatSheaf).mapIso
    ((SheafOfModules.pullbackIso g.toRingCatSheafHom).app G).symm
  let ηF : @Quiver.Hom (PresheafOfModules.{u} (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)) _ PF (Sy.obj PF).val := ηY.app PF
  let ηG : @Quiver.Hom (PresheafOfModules.{u} (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)) _ PG (Sy.obj PG).val := ηY.app PG
  let mη : @Quiver.Hom (PresheafOfModules.{u} (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)) _ (PF ⊗ PG) ((Sy.obj PF).val ⊗ (Sy.obj PG).val) := ηF ⊗ₘ ηG
  let mI : @Quiver.Hom (PresheafOfModules.{u} (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)) _ ((Sy.obj PF).val ⊗ (Sy.obj PG).val) Q := iF.hom ⊗ₘ iG.hom
  /- Sheafification inverts `ηF ⊗ ηG`: both units are local isomorphisms, and Tau Ceti's
  `PresheafOfModules.isMonoidal_inverseImage_W_toPresheaf` makes this class monoidal. -/
  have hSheaf : IsIso (Sy.map mη) := by
    have : Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y)
        (F₁ := Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) (F₂ := Y.ringCatSheaf.obj) (𝟙 _) :=
      inferInstanceAs (Presheaf.IsLocallyInjective _ (𝟙 Y.ringCatSheaf.obj))
    have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y)
        (F := Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) (G := Y.ringCatSheaf.obj) (𝟙 _) :=
      inferInstanceAs (Presheaf.IsLocallySurjective _ (𝟙 Y.ringCatSheaf.obj))
    have hWη : ∀ M : PresheafOfModules.{u} (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat), (Opens.grothendieckTopology Y).W
        ((PresheafOfModules.toPresheaf _).map (show M ⟶ (Sy.obj M).val from ηY.app M)) := by
      intro M
      rw [GrothendieckTopology.W_iff_isLocallyBijective]
      exact ⟨(inferInstance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y)
          (CategoryTheory.toSheafify _ M.presheaf)),
        (inferInstance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y)
          (CategoryTheory.toSheafify _ M.presheaf))⟩
    have hWm : ((Opens.grothendieckTopology Y).W (A := AddCommGrpCat.{u})).inverseImage
        (PresheafOfModules.toPresheaf.{u} (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)) mη :=
      MorphismProperty.tensorHom_mem _ ηF ηG (hWη PF) (hWη PG)
    have hW := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
      (R₀ := Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat) (R := Y.ringCatSheaf) (𝟙 _)
    rw [hW] at hWm
    exact hWm
  let c := (SheafOfModules.sheafificationCompPullback (φ := g.toRingCatSheafHom)).app P
  let θ : (Scheme.Modules.pullback g).obj («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G).1 ≅ («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y FY GY).1 := by
    exact eqToIso (congrArg (Scheme.Modules.pullback g).obj hXe.symm) ≪≫ c ≪≫ Sy.mapIso θp ≪≫
      @asIso _ _ _ _ (Sy.map mη) hSheaf ≪≫ Sy.mapIso (iF ⊗ᵢ iG) ≪≫ eqToIso hYe
  refine ⟨θ, ?_⟩
  intro s t
  let V : Opens Y := (Opens.map g.base).obj ⊤
  let w : P.obj (op ⊤) := s ⊗ₜ[X.presheaf.obj (op ⊤)] t
  let z := (ηX.app P).app (op ⊤) w
  have gen : ∀ (T : X.Modules) (e : Sx.obj P = T),
      (eqToHom (congrArg (Scheme.Modules.pullback g).obj e.symm)).val.app (op V)
        ((A.unit.app T).val.app (op ⊤) ((eqToHom e).val.app (op ⊤) z)) =
      (A.unit.app (Sx.obj P)).val.app (op ⊤) z := by
    intro T e
    subst e
    rfl
  have hA := Adjunction.unit_leftAdjointUniq_hom_app
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).comp A)
    (adjp.comp (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj))) P
  have e1 : (c.hom.val.app (op V)) (((A.unit.app (Sx.obj P)).val.app (op ⊤)) z) =
      (ηY.app (Ppull.obj P)).app (op V) ((adjp.unit.app P).app (op ⊤) w) := by
    have := congrArg (fun f => (f.app (op ⊤)) w) hA
    exact this
  have nat : ∀ {M N : PresheafOfModules (Y.presheaf ⋙ CategoryTheory.forget₂ CommRingCat RingCat)}
      (f : M ⟶ N) (y : M.obj (op V)),
      ((Sy.map f).val.app (op V)) ((ηY.app M).app (op V) y) = (ηY.app N).app (op V) (f.app (op V) y) := by
    intro M N f y
    exact (congrArg (fun k => k.app (op V) y) (ηY.naturality f)).symm
  have es : ∀ (H : X.Modules) (r : H.val.obj (op ⊤)),
      (((SheafOfModules.pullbackIso g.toRingCatSheafHom).app H).inv.val.app (op V))
        ((ηY.app (Ppull.obj H.val)).app (op V) ((adjp.unit.app H.val).app (op ⊤) r)) =
      ((A.unit.app H).val.app (op ⊤)) r := by
    intro H r
    have hPc := Adjunction.unit_leftAdjointUniq_hom_app A
      (SheafOfModules.PullbackConstruction.adjunction g.toRingCatSheafHom) H
    have h1 := congrArg (fun f => f.val.app (op ⊤) r) hPc
    have h2 := congrArg (fun f => f.val.app (op V) ((A.unit.app H).val.app (op ⊤) r))
      ((SheafOfModules.pullbackIso g.toRingCatSheafHom).app H).hom_inv_id
    refine Eq.trans ?_ h2
    exact congrArg (fun y => (((SheafOfModules.pullbackIso g.toRingCatSheafHom).app H).inv.val.app
      (op V)) y) h1.symm
  show (eqToHom hYe).val.app (op V) ((Sy.map mI).val.app (op V)
      ((Sy.map mη).val.app (op V)
        ((Sy.map θp.hom).val.app (op V) (c.hom.val.app (op V)
          ((eqToHom (congrArg (Scheme.Modules.pullback g).obj hXe.symm)).val.app (op V)
            ((A.unit.app («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» X F G).1).val.app (op ⊤) ((eqToHom hXe).val.app (op ⊤) z))))))) =
    (eqToHom hYe).val.app (op V) ((ηY.app Q).app (op V)
      ((A.unit.app F).val.app (op ⊤) s ⊗ₜ[Y.presheaf.obj (op V)] (A.unit.app G).val.app (op ⊤) t))
  rw [gen _ hXe, e1]
  refine congrArg (fun y => (eqToHom hYe).val.app (op V) y) ?_
  refine (congrArg (fun y => (Sy.map mI).val.app (op V) ((Sy.map mη).val.app (op V) y))
    (nat θp.hom ((adjp.unit.app P).app (op ⊤) w))).trans ?_
  refine (congrArg (fun y => (Sy.map mI).val.app (op V) ((Sy.map mη).val.app (op V)
    ((ηY.app _).app (op V) y))) (hθp ⊤ s t)).trans ?_
  refine (congrArg (fun y => (Sy.map mI).val.app (op V) y) (nat mη _)).trans ?_
  refine (nat mI _).trans ?_
  refine congrArg (fun y => (ηY.app Q).app (op V) y) ?_
  rw [← es F s, ← es G t]
  rfl
