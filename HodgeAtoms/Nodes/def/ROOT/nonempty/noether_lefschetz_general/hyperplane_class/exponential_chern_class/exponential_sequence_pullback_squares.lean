module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
public import HodgeAtoms.Nodes.Concepts.AnalyticExponentialSequencePullbackNaturalityChild1
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.SuccPred.Fin

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Limits
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- Pullback along a holomorphic map sends the exponential sequence of the target to the
exponential sequence of the source, up to the canonical identifications on constant sheaves and
on holomorphic units. -/
@[blueprint "exponential_sequence_pullback_squares"]
theorem exponentialSequence_pullback_squares
    (d e : ℕ) (Y X : Type)
    [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    [TopologicalSpace X] [ChartedSpace (Fin e → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin e → ℂ) ω X]
    (f : ContMDiffMap 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ) X Y ω) :
    let fTop : TopCat.of X ⟶ TopCat.of Y :=
      TopCat.ofHom ⟨(f : X → Y), f.contMDiff.continuous⟩
    let JX := Opens.grothendieckTopology (TopCat.of X)
    let JY := Opens.grothendieckTopology (TopCat.of Y)
    let ZY : Sheaf JY AddCommGrpCat.{0} :=
      (constantSheaf JY AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))
    let ZX : Sheaf JX AddCommGrpCat.{0} :=
      (constantSheaf JX AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))
    let P : Sheaf JY AddCommGrpCat.{0} ⥤ Sheaf JX AddCommGrpCat.{0} :=
      TopCat.Sheaf.pullback AddCommGrpCat.{0} fTop
    letI : RepresentablyFlat (Opens.map fTop) :=
      (fun {A B : TopCat.{0}} (g : A ⟶ B) => (inferInstance : RepresentablyFlat (Opens.map g))) fTop
    letI : (Opens.map fTop).IsContinuous JY JX :=
      (fun {A B : TopCat.{0}} (g : A ⟶ B) =>
        (inferInstance : (Opens.map g).IsContinuous (Opens.grothendieckTopology B)
          (Opens.grothendieckTopology A))) fTop
    letI : PreservesFiniteLimits P :=
      Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
        (Opens.map fTop) AddCommGrpCat.{0} JY JX
    letI : P.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback fTop AddCommGrpCat.{0}
    letI : PreservesColimits P :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop).leftAdjoint_preservesColimits
    letI : P.Additive := Functor.additive_of_preserves_binary_products P
    letI : PreservesFiniteColimits P := inferInstance
    let α : P.obj ZY ≅ ZX :=
      (Adjunction.leftAdjointUniq
        ((constantSheafAdj JY AddCommGrpCat.{0} Limits.isTerminalTop).comp
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop))
        (constantSheafAdj JX AddCommGrpCat.{0} Limits.isTerminalTop)).app
          (AddCommGrpCat.of (ULift ℤ))
    let uPull : P.obj ((Sheaf.additiveUnitsFunctor JY).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)) ⟶
        (Sheaf.additiveUnitsFunctor JX).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X) :=
      holomorphicUnitPullback (d := e) (e := d) (Y := X) (X := Y) f
    ∃ τ₂ : ((exponentialSequence d Y).map P).X₂ ⟶ (exponentialSequence e X).X₂,
      α.hom ≫ (exponentialSequence e X).f =
          ((exponentialSequence d Y).map P).f ≫ τ₂ ∧
        τ₂ ≫ (exponentialSequence e X).g =
          ((exponentialSequence d Y).map P).g ≫ uPull := by
  intro fTop JX JY ZY ZX P α uPull
  let FY := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y
  let FX := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X
  let adjPull := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop
  let adjY := constantSheafAdj JY AddCommGrpCat.{0} Limits.isTerminalTop
  let adjX := constantSheafAdj JX AddCommGrpCat.{0} Limits.isTerminalTop
  let ringDirectImage : FY ⟶ (TopCat.Sheaf.pushforward CommRingCat fTop).obj FX :=
    TauCeti.holomorphicStructureSheaf.homOfContMDiff 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff
  let addDirectImage : (exponentialSequence d Y).X₂ ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} fTop).obj (exponentialSequence e X).X₂ :=
    { hom :=
        { app := fun U =>
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).map
              (ringDirectImage.hom.app U)
          naturality := fun U V i => by
            simpa [exponentialSequence] using congrArg
              (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).map
              (ringDirectImage.hom.naturality i) } }
  let τ₂ : P.obj (exponentialSequence d Y).X₂ ⟶ (exponentialSequence e X).X₂ :=
    (adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₂).symm
      addDirectImage
  refine ⟨τ₂, ?_, ?_⟩
  · -- Left square: α.hom ≫ (exponentialSequence e X).f = P.map (exponentialSequence d Y).f ≫ τ₂
    let A := AddCommGrpCat.of (ULift.{0} ℤ)
    have hsq1 :
        ((adjY.comp adjPull).homEquiv A (exponentialSequence e X).X₂)
          (α.hom ≫ (exponentialSequence e X).f) =
        ((adjY.comp adjPull).homEquiv A (exponentialSequence e X).X₂)
          (P.map (exponentialSequence d Y).f ≫ τ₂) := by
      have hlhs :
          ((adjY.comp adjPull).homEquiv A (exponentialSequence e X).X₂)
            (α.hom ≫ (exponentialSequence e X).f) =
          adjX.unit.app A ≫
            ((sheafSections JX AddCommGrpCat.{0}).obj (op (⊤ : Opens (TopCat.of X)))).map
              (exponentialSequence e X).f := by
        have hnat :=
          (adjY.comp adjPull).homEquiv_naturality_right (X := A) (Y := ZX)
            (Y' := (exponentialSequence e X).X₂) α.hom (exponentialSequence e X).f
        have hα :
            ((adjY.comp adjPull).homEquiv A ZX) α.hom = adjX.unit.app A :=
          Adjunction.homEquiv_leftAdjointUniq_hom_app (adjY.comp adjPull) adjX A
        rw [hnat, hα]
        rfl
      have hrhs :
          ((adjY.comp adjPull).homEquiv A (exponentialSequence e X).X₂)
            (P.map (exponentialSequence d Y).f ≫ τ₂) =
          adjY.unit.app A ≫
            ((sheafSections JY AddCommGrpCat.{0}).obj (op (⊤ : Opens (TopCat.of Y)))).map
              (exponentialSequence d Y).f ≫
            ((sheafSections JY AddCommGrpCat.{0}).obj (op (⊤ : Opens (TopCat.of Y)))).map
              addDirectImage := by
        change adjY.homEquiv A
            ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} fTop).obj (exponentialSequence e X).X₂)
            (adjPull.homEquiv ZY (exponentialSequence e X).X₂
              (P.map (exponentialSequence d Y).f ≫ τ₂)) = _
        have hnatL :
            adjPull.homEquiv ZY (exponentialSequence e X).X₂
              (P.map (exponentialSequence d Y).f ≫ τ₂) =
            (exponentialSequence d Y).f ≫
              adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₂ τ₂ :=
          adjPull.homEquiv_naturality_left (X' := ZY) (X := (exponentialSequence d Y).X₂)
            (Y := (exponentialSequence e X).X₂) (exponentialSequence d Y).f τ₂
        have hτ : adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₂ τ₂ =
            addDirectImage := Equiv.apply_symm_apply _ _
        have hnatR :=
          adjY.homEquiv_naturality_right (X := A) (Y := (exponentialSequence d Y).X₂)
            (Y' := (TopCat.Sheaf.pushforward AddCommGrpCat.{0} fTop).obj
              (exponentialSequence e X).X₂)
            (exponentialSequence d Y).f addDirectImage
        rw [hnatL, hτ]
        erw [hnatR]
        erw [Adjunction.homEquiv_unit]
        simp only [Category.assoc]
      rw [hlhs, hrhs]
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro n
      have hunitX : adjX.unit.app A =
          (toSheafify JX ((Functor.const (Opens (TopCat.of X))ᵒᵖ).obj A)).app
            (op (⊤ : Opens (TopCat.of X))) := by
        simp only [adjX, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
          sheafificationAdjunction_unit_app]
        rfl
      have hunitY : adjY.unit.app A =
          (toSheafify JY ((Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj A)).app
            (op (⊤ : Opens (TopCat.of Y))) := by
        simp only [adjY, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
          sheafificationAdjunction_unit_app]
        rfl
      change ((exponentialSequence e X).f.hom.app (op (⊤ : Opens X)))
          ((adjX.unit.app A) n) =
        (addDirectImage.hom.app (op ⊤))
          (((exponentialSequence d Y).f.hom.app (op (⊤ : Opens Y)))
            ((adjY.unit.app A) n))
      rw [hunitX, hunitY, exponentialSequence_f_on_constant e X ⊤ n,
        exponentialSequence_f_on_constant d Y ⊤ n]
      have haddTop :
          (addDirectImage.hom.app (op (⊤ : Opens Y)))
              (algebraMap ℂ (FY.obj.obj (op ⊤)) (n.down : ℂ)) =
            TauCeti.holomorphicStructureSheaf.precomp 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff (op ⊤)
              (algebraMap ℂ (FY.obj.obj (op ⊤)) (n.down : ℂ)) := by
        change ((ringDirectImage.hom.app (op (⊤ : Opens Y))).hom
            (algebraMap ℂ (FY.obj.obj (op ⊤)) (n.down : ℂ))) = _
        dsimp only [ringDirectImage]
        rw [TauCeti.holomorphicStructureSheaf.homOfContMDiff_app]
        rfl
      rw [haddTop]
      apply TauCeti.holomorphicStructureSheaf.ext
      intro x
      have hpre :
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) X (op ⊤)
            (TauCeti.holomorphicStructureSheaf.precomp 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff (op ⊤)
              (algebraMap ℂ (FY.obj.obj (op ⊤)) (n.down : ℂ))) x =
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y (op ⊤)
            (algebraMap ℂ (FY.obj.obj (op ⊤)) (n.down : ℂ)) ⟨f x.val, trivial⟩ :=
        TauCeti.holomorphicStructureSheaf.precomp_apply 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff (op ⊤)
          (algebraMap ℂ (FY.obj.obj (op ⊤)) (n.down : ℂ)) x
      rw [hpre]
      exact (TauCeti.holomorphicStructureSheaf.algebraMap_apply _ _ _).trans
        (TauCeti.holomorphicStructureSheaf.algebraMap_apply _ _ _).symm
    exact ((adjY.comp adjPull).homEquiv A (exponentialSequence e X).X₂).injective hsq1
  · -- Right square: τ₂ ≫ (exponentialSequence e X).g = P.map (exponentialSequence d Y).g ≫ uPull
    have hsq2 :
        (adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₃)
          (τ₂ ≫ (exponentialSequence e X).g) =
        (adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₃)
          (P.map (exponentialSequence d Y).g ≫ uPull) := by
      have hlhs :
          (adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₃)
            (τ₂ ≫ (exponentialSequence e X).g) =
          addDirectImage ≫
            (TopCat.Sheaf.pushforward AddCommGrpCat.{0} fTop).map (exponentialSequence e X).g := by
        rw [Adjunction.homEquiv_naturality_right]
        have hτ : adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₂ τ₂ =
            addDirectImage := Equiv.apply_symm_apply _ _
        rw [hτ]
      have hring :
          ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat fTop).homEquiv
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X))
            (holomorphicFunctionPullback (d := e) (e := d) (Y := X) (X := Y) f) =
          ringDirectImage := by
        unfold holomorphicFunctionPullback
        exact Equiv.apply_symm_apply _ _
      have hu :
          (adjPull.homEquiv (exponentialSequence d Y).X₃ (exponentialSequence e X).X₃) uPull =
          { hom :=
              { app := fun U =>
                  AddCommGrpCat.ofHom <|
                    MonoidHom.toAdditive (Units.map (ringDirectImage.hom.app U).hom.toMonoidHom)
                naturality := fun U V i => by
                  ext u
                  change Additive.ofMul
                      (Units.map (ringDirectImage.hom.app V).hom.toMonoidHom
                        (Units.map (FY.obj.map i).hom.toMonoidHom (Additive.toMul u))) =
                    Additive.ofMul
                      (Units.map (FX.obj.map ((Opens.map fTop).map i.unop).op).hom.toMonoidHom
                        (Units.map (ringDirectImage.hom.app U).hom.toMonoidHom (Additive.toMul u)))
                  apply congrArg Additive.ofMul
                  apply Units.ext
                  exact congrArg (fun m => m.hom
                      ((Additive.toMul u : (FY.obj.obj U)ˣ) : FY.obj.obj U))
                    (ringDirectImage.hom.naturality i) } } := by
        dsimp only [uPull]
        unfold holomorphicUnitPullback
        dsimp only
        erw [Equiv.apply_symm_apply]
        apply Sheaf.hom_ext
        ext U u
        have hring_app :
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat fTop).homEquiv
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
                (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X))
              (holomorphicFunctionPullback (d := e) (e := d) (Y := X) (X := Y) f)).hom.app U =
            ringDirectImage.hom.app U :=
          congrArg (fun m => m.hom.app U) hring
        change (AddCommGrpCat.ofHom
            (MonoidHom.toAdditive (Units.map
              ((((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat fTop).homEquiv
                  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
                  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X))
                (holomorphicFunctionPullback (d := e) (e := d) (Y := X) (X := Y) f)).hom.app U).hom.toMonoidHom))).hom u = _
        rw [hring_app]
        rfl
      have hrhs :
          (adjPull.homEquiv (exponentialSequence d Y).X₂ (exponentialSequence e X).X₃)
            (P.map (exponentialSequence d Y).g ≫ uPull) =
          (exponentialSequence d Y).g ≫
            (adjPull.homEquiv (exponentialSequence d Y).X₃ (exponentialSequence e X).X₃) uPull :=
        Adjunction.homEquiv_naturality_left adjPull _ _
      rw [hlhs, hrhs, hu]
      apply Sheaf.hom_ext
      ext U g
      let g' : FY.obj.obj U := g
      apply Additive.toMul.injective
      apply Units.ext
      apply TauCeti.holomorphicStructureSheaf.ext
      intro x
      have hexpX : ∀ (s : FX.obj.obj ((Opens.map fTop).op.obj U)),
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) X ((Opens.map fTop).op.obj U)
            (Additive.toMul ((exponentialSequence e X).g.hom.app ((Opens.map fTop).op.obj U) s)).val
            x =
          Complex.exp (2 * Real.pi * Complex.I * s x) := by
        intro s
        unfold exponentialSequence
        exact TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ x
      have hexpY : ∀ (y : U.unop),
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) Y U
            (Additive.toMul ((exponentialSequence d Y).g.hom.app U g')).val y =
          Complex.exp (2 * Real.pi * Complex.I * g' y) := by
        intro y
        unfold exponentialSequence
        exact TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ y
      have hringU :
          ringDirectImage.hom.app U =
            CommRingCat.ofHom
              (TauCeti.holomorphicStructureSheaf.precomp 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff U) :=
        TauCeti.holomorphicStructureSheaf.homOfContMDiff_app 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff U
      change TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) X ((Opens.map fTop).op.obj U)
          (Additive.toMul
            ((exponentialSequence e X).g.hom.app ((Opens.map fTop).op.obj U)
              ((ringDirectImage.hom.app U).hom g'))).val x =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) X ((Opens.map fTop).op.obj U)
          ((ringDirectImage.hom.app U).hom
            (Additive.toMul ((exponentialSequence d Y).g.hom.app U g')).val) x
      rw [hexpX ((ringDirectImage.hom.app U).hom g'), hringU]
      change Complex.exp (2 * Real.pi * Complex.I *
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) X ((Opens.map fTop).op.obj U)
            (TauCeti.holomorphicStructureSheaf.precomp 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff U g') x) =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) X ((Opens.map fTop).op.obj U)
          (TauCeti.holomorphicStructureSheaf.precomp 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff U
            (Additive.toMul ((exponentialSequence d Y).g.hom.app U g')).val) x
      erw [TauCeti.holomorphicStructureSheaf.precomp_apply,
        TauCeti.holomorphicStructureSheaf.precomp_apply]
      exact (hexpY ⟨f x.val, x.property⟩).symm
    exact (adjPull.homEquiv _ _).injective hsq2

end HodgeAtoms
