module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_flat_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Flat base change for conormal sheaves and its étale module realization bridge

Bridges `HodgeAtoms.conormalSquareFlatIso` (flat base change for the conormal sheaf of a closed
immersion of schemes) to `Stack.conormalCartesianMap`, its sections on pullbacks along étale chart
maps, and its induced isomorphism on `etaleModuleRealization`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- For a Cartesian square of closed immersions of schemes with flat ambient base change, the
conormal comparison map `g^* (I / I²) ⟶ I' / I'²` is an isomorphism. -/
theorem conormalCartesianMap_isIso_of_flat {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) :
    IsIso (Stack.conormalCartesianMap sq) := by
  rw [Stack.conormalCartesianMap_eq_conormalSquareMap]
  exact conormalSquareFlatIso sq

/-- Pulling back `Stack.conormalCartesianMap` along any morphism of schemes yields an isomorphism
on sections over every open subset whenever the ambient base change is flat. -/
theorem conormalCartesianMap_pullback_app_bijective {U U' P P' T' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) (u : T' ⟶ U') (V : T'.Opens) :
    Function.Bijective
      (((Scheme.Modules.pullback u).map (Stack.conormalCartesianMap sq)).app V) := by
  have : IsIso (Stack.conormalCartesianMap sq) := conormalCartesianMap_isIso_of_flat sq
  let e : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback g).obj i.conormal.obj) ≅
      (Scheme.Modules.pullback u).obj i'.conormal.obj :=
    (Scheme.Modules.pullback u).mapIso (asIso (Stack.conormalCartesianMap sq))
  have h1 : ∀ s, (e.inv.app V) ((e.hom.app V) s) = s := fun s => by
    have h := congrArg (fun k => k.app V s) e.hom_inv_id
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h
    exact h
  have h2 : ∀ s, (e.hom.app V) ((e.inv.app V) s) = s := fun s => by
    have h := congrArg (fun k => k.app V s) e.inv_hom_id
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h
    exact h
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-- Naturality of big-site restriction with respect to morphisms of `O_Z`-modules. -/
theorem bigSectionsRestrict_map {Z : Scheme.{u}} {M N : Z.Modules} (α : M ⟶ N)
    {T' T : Over Z} (f : T' ⟶ T) (s : Γ((Scheme.Modules.pullback T.hom).obj M, ⊤)) :
    Scheme.Modules.bigSectionsRestrict N f (((Scheme.Modules.pullback T.hom).map α).app ⊤ s) =
      ((Scheme.Modules.pullback T'.hom).map α).app ⊤ (Scheme.Modules.bigSectionsRestrict M f s) := by
  rw [Scheme.Modules.bigSectionsRestrict_apply, Scheme.Modules.bigSectionsRestrict_apply,
    ← Scheme.Hom.pullbackSections_naturality]
  have h1 : (Scheme.Modules.pullback f.left).map ((Scheme.Modules.pullback T.hom).map α) ≫
      (Scheme.Modules.pullbackComp f.left T.hom).hom.app N =
      (Scheme.Modules.pullbackComp f.left T.hom).hom.app M ≫
      (Scheme.Modules.pullback (f.left ≫ T.hom)).map α :=
    (Scheme.Modules.pullbackComp f.left T.hom).hom.naturality α
  have h2 : (Scheme.Modules.pullback (f.left ≫ T.hom)).map α ≫
      (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N =
      (Scheme.Modules.pullbackCongr (Over.w f)).hom.app M ≫
      (Scheme.Modules.pullback T'.hom).map α :=
    (Scheme.Modules.pullbackCongr (Over.w f)).hom.naturality α
  have hnat : (Scheme.Modules.pullback f.left).map ((Scheme.Modules.pullback T.hom).map α) ≫
      ((Scheme.Modules.pullbackComp f.left T.hom).hom.app N ≫
       (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N) =
      ((Scheme.Modules.pullbackComp f.left T.hom).hom.app M ≫
       (Scheme.Modules.pullbackCongr (Over.w f)).hom.app M) ≫
       (Scheme.Modules.pullback T'.hom).map α :=
    calc (Scheme.Modules.pullback f.left).map ((Scheme.Modules.pullback T.hom).map α) ≫
          ((Scheme.Modules.pullbackComp f.left T.hom).hom.app N ≫
           (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N)
      _ = ((Scheme.Modules.pullback f.left).map ((Scheme.Modules.pullback T.hom).map α) ≫
           (Scheme.Modules.pullbackComp f.left T.hom).hom.app N) ≫
           (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N := (Category.assoc _ _ _).symm
      _ = ((Scheme.Modules.pullbackComp f.left T.hom).hom.app M ≫
           (Scheme.Modules.pullback (f.left ≫ T.hom)).map α) ≫
           (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N := congrArg (· ≫ _) h1
      _ = (Scheme.Modules.pullbackComp f.left T.hom).hom.app M ≫
          ((Scheme.Modules.pullback (f.left ≫ T.hom)).map α ≫
           (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N) := Category.assoc _ _ _
      _ = (Scheme.Modules.pullbackComp f.left T.hom).hom.app M ≫
          ((Scheme.Modules.pullbackCongr (Over.w f)).hom.app M ≫
           (Scheme.Modules.pullback T'.hom).map α) := congrArg (_ ≫ ·) h2
      _ = ((Scheme.Modules.pullbackComp f.left T.hom).hom.app M ≫
           (Scheme.Modules.pullbackCongr (Over.w f)).hom.app M) ≫
           (Scheme.Modules.pullback T'.hom).map α := (Category.assoc _ _ _).symm
  have h := congrArg (fun k => k.app ⊤
    (f.left.pullbackSections ((Scheme.Modules.pullback T.hom).obj M) ⊤ s)) hnat
  simp only [Scheme.Modules.Hom.comp_app] at h ⊢
  exact h

/-- Functoriality of `etaleModuleRealization` in morphisms of quasi-coherent `O_Z`-modules. -/
def etaleModuleRealizationMap (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    {M N : Z.Modules} (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (α : M ⟶ N) :
    etaleModuleRealization X Z g M hM ⟶ etaleModuleRealization X Z g N hN where
  val :=
    { app := fun T =>
        ModuleCat.ofHom
          (X := (etaleModuleRealization X Z g M hM).val.obj T)
          (Y := (etaleModuleRealization X Z g N hN).val.obj T)
          { toFun := fun m =>
              ULift.up (((Scheme.Modules.pullback
                (schemeChartToBase T.unop (ofPresheafHom g.hom))).map α).app ⊤
                (show Γ((Scheme.Modules.pullback
                  (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from m.down))
            map_add' := fun x y => by
              apply ULift.ext
              exact map_add
                (((Scheme.Modules.pullback
                  (schemeChartToBase T.unop (ofPresheafHom g.hom))).map α).app ⊤).hom
                (show Γ((Scheme.Modules.pullback
                  (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from x.down)
                (show Γ((Scheme.Modules.pullback
                  (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from y.down)
            map_smul' := fun r m => by
              apply ULift.ext
              let img : (etaleModuleRealization X Z g N hN).val.obj T :=
                ULift.up (((Scheme.Modules.pullback
                  (schemeChartToBase T.unop (ofPresheafHom g.hom))).map α).app ⊤
                  (show Γ((Scheme.Modules.pullback
                    (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from m.down))
              change (((Scheme.Modules.pullback
                (schemeChartToBase T.unop (ofPresheafHom g.hom))).map α).app ⊤)
                  (show Γ((Scheme.Modules.pullback
                    (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from
                    (r • m).down) =
                (r • img).down
              rw [etaleModuleRealization_smul_down X Z g M hM T.unop r m,
                etaleModuleRealization_smul_down X Z g N hN T.unop r img]
              exact Scheme.Modules.Hom.app_smul
                ((Scheme.Modules.pullback
                  (schemeChartToBase T.unop (ofPresheafHom g.hom))).map α) _
                (show Γ((Scheme.Modules.pullback
                  (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from m.down) }
      naturality := fun {T T'} f => by
        apply ConcreteCategory.hom_ext
        intro m
        apply ULift.ext
        let img : (etaleModuleRealization X Z g N hN).val.obj T :=
          ULift.up (((Scheme.Modules.pullback
            (schemeChartToBase T.unop (ofPresheafHom g.hom))).map α).app ⊤
            (show Γ((Scheme.Modules.pullback
              (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from m.down))
        change (((Scheme.Modules.pullback
            (schemeChartToBase T'.unop (ofPresheafHom g.hom))).map α).app ⊤)
            (show Γ((Scheme.Modules.pullback
              (schemeChartToBase T'.unop (ofPresheafHom g.hom))).obj M, ⊤) from
              ((etaleModuleRealization X Z g M hM).val.map f.unop.op m).down) =
          ((etaleModuleRealization X Z g N hN).val.map f.unop.op img).down
        rw [etaleModuleRealization_map_down_eq X Z g M hM f.unop m,
          etaleModuleRealization_map_down_eq X Z g N hN f.unop img]
        exact (bigSectionsRestrict_map α
          (Over.homMk
            (U := Over.mk (schemeChartToBase T'.unop (ofPresheafHom g.hom)))
            (V := Over.mk (schemeChartToBase T.unop (ofPresheafHom g.hom)))
            (dmEtaleChartMap (Z := ofAlgSpace X) (W := T.unop) (W' := T'.unop) f.unop.hom)
            (dmEtaleChartMap_comp_schemeChartToBase f.unop (ofPresheafHom g.hom)))
          (show Γ((Scheme.Modules.pullback
            (schemeChartToBase T.unop (ofPresheafHom g.hom))).obj M, ⊤) from m.down)).symm }

/-- Action of `etaleModuleRealizationMap` on sections over a scheme chart. -/
theorem etaleModuleRealizationMap_app_down (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    {M N : Z.Modules} (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (α : M ⟶ N)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (m : (etaleModuleRealization X Z g M hM).val.obj (op T)) :
    ((etaleModuleRealizationMap X Z g hM hN α).val.app (op T) m).down =
      ((Scheme.Modules.pullback (schemeChartToBase T (ofPresheafHom g.hom))).map α).app ⊤
        (show Γ((Scheme.Modules.pullback
          (schemeChartToBase T (ofPresheafHom g.hom))).obj M, ⊤) from m.down) := by
  rfl

/-- `etaleModuleRealizationMap` sends the identity morphism to the identity. -/
theorem etaleModuleRealizationMap_id (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (M : Z.Modules) (hM : M.IsQuasicoherent) :
    etaleModuleRealizationMap X Z g hM hM (𝟙 M) = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨T⟩
  apply ConcreteCategory.hom_ext
  intro m
  apply ULift.ext
  rw [etaleModuleRealizationMap_app_down, CategoryTheory.Functor.map_id, Scheme.Modules.Hom.id_app]
  rfl

/-- `etaleModuleRealizationMap` preserves composition. -/
theorem etaleModuleRealizationMap_comp (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    {L M N : Z.Modules} (hL : L.IsQuasicoherent) (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) (α : L ⟶ M) (β : M ⟶ N) :
    etaleModuleRealizationMap X Z g hL hN (α ≫ β) =
      etaleModuleRealizationMap X Z g hL hM α ≫ etaleModuleRealizationMap X Z g hM hN β := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨T⟩
  apply ConcreteCategory.hom_ext
  intro m
  apply ULift.ext
  rw [etaleModuleRealizationMap_app_down]
  change (((Scheme.Modules.pullback (schemeChartToBase T (ofPresheafHom g.hom))).map
      (α ≫ β)).app ⊤
      (show Γ((Scheme.Modules.pullback
        (schemeChartToBase T (ofPresheafHom g.hom))).obj L, ⊤) from m.down)) =
    (((Scheme.Modules.pullback (schemeChartToBase T (ofPresheafHom g.hom))).map β).app ⊤
      (((Scheme.Modules.pullback (schemeChartToBase T (ofPresheafHom g.hom))).map α).app ⊤
        (show Γ((Scheme.Modules.pullback
          (schemeChartToBase T (ofPresheafHom g.hom))).obj L, ⊤) from m.down)))
  rw [Functor.map_comp, Scheme.Modules.Hom.comp_app]
  rfl

/-- `etaleModuleRealizationMap` preserves isomorphisms. -/
theorem etaleModuleRealizationMap_isIso (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    {M N : Z.Modules} (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (α : M ⟶ N) [IsIso α] :
    IsIso (etaleModuleRealizationMap X Z g hM hN α) := by
  refine ⟨⟨etaleModuleRealizationMap X Z g hN hM (inv α), ?_, ?_⟩⟩
  · rw [← etaleModuleRealizationMap_comp, IsIso.hom_inv_id, etaleModuleRealizationMap_id]
  · rw [← etaleModuleRealizationMap_comp, IsIso.inv_hom_id, etaleModuleRealizationMap_id]

/-- For a Cartesian square of closed immersions with flat ambient base change, the morphism
induced by `Stack.conormalCartesianMap` on the étale module realization is an isomorphism. -/
theorem etaleModuleRealization_conormalCartesianMap_isIso (X : AlgSpace.{u})
    {U U' P P' : Scheme.{u}} (gX : X ⟶ AlgSpace.ofScheme.obj U')
    {i : U ⟶ P} {i' : U' ⟶ P'} {g : U' ⟶ U} {r : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i'] [Flat r]
    (sq : IsPullback i' g r i) :
    IsIso (etaleModuleRealizationMap X U' gX
      (by
        have : i.conormal.obj.IsQuasicoherent := conormalSheaf_isQuasicoherent i
        exact Scheme.Modules.isQuasicoherent_pullback g i.conormal.obj)
      (conormalSheaf_isQuasicoherent i')
      (Stack.conormalCartesianMap sq)) := by
  have : IsIso (Stack.conormalCartesianMap sq) := conormalCartesianMap_isIso_of_flat sq
  exact etaleModuleRealizationMap_isIso X U' gX _ _ (Stack.conormalCartesianMap sq)

end HodgeAtoms
