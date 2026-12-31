module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Representability
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.RepresentedBy

public section
universe w u
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

namespace HodgeAtoms.Stack
variable {S B : Scheme.{u}} (q : S ⟶ B) (G : Over B) (F : (Over S)ᵒᵖ ⥤ Type w)
  (act : ∀ T : Over S, (Over.mk (T.hom ≫ q) ⟶ G) → F.obj (op T) → F.obj (op T))

/-- If the points of `G` act simply transitively and naturally on the sections of `F`, and `F` has
a section `s` over `V`, then the pullback of `G` to `V` represents `F` over `V`. -/
theorem nonempty_representableBy_of_section
    (act_map : ∀ {T T' : Over S} (a : T' ⟶ T) (g : Over.mk (T.hom ≫ q) ⟶ G) (v : F.obj (op T)),
      F.map a.op (act T g v) =
        act T' ((Over.homMk a.left (by simp) : Over.mk (T'.hom ≫ q) ⟶ Over.mk (T.hom ≫ q)) ≫ g)
          (F.map a.op v))
    (act_unique : ∀ (T : Over S) (v v' : F.obj (op T)), ∃! g, act T g v' = v)
    {V : Scheme.{u}} (j : V ⟶ S) (s : F.obj (op (Over.mk j))) :
    Nonempty (((Over.map j).op ⋙ F).RepresentableBy (Over.mk (pullback.fst (j ≫ q) G.hom))) := by
  let Z : Over V := Over.mk (pullback.fst (j ≫ q) G.hom)
  let t : ∀ T : Over V, (Over.map j).obj T ⟶ Over.mk j := fun T => Over.homMk T.hom
  let γ : Over.mk (((Over.map j).obj Z).hom ≫ q) ⟶ G :=
    Over.homMk (pullback.snd (j ≫ q) G.hom)
      (by simpa [Z] using (pullback.condition (f := j ≫ q) (g := G.hom)).symm)
  let x : ((Over.map j).op ⋙ F).obj (op Z) := act _ γ (F.map (t Z).op s)
  refine ⟨Functor.IsRepresentedBy.representableBy (x := x) ⟨fun {T} => ?_⟩⟩
  have key : ∀ f : T ⟶ Z, ((Over.map j).op ⋙ F).map f.op x =
      act ((Over.map j).obj T)
        ((Over.homMk f.left ((Category.assoc _ _ _).symm.trans
            (congrArg (fun k => k ≫ q) (Over.w ((Over.map j).map f)))) :
          Over.mk (((Over.map j).obj T).hom ≫ q) ⟶ Over.mk (((Over.map j).obj Z).hom ≫ q)) ≫ γ)
        (F.map (t T).op s) := by
    intro f
    refine (act_map ((Over.map j).map f) γ (F.map (t Z).op s)).trans ?_
    refine congrArg _ ?_
    rw [← Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun k : (Over.map j).obj T ⟶ Over.mk j => F.map k.op s) ?_
    ext
    exact Over.w f
  constructor
  · intro f f' hff
    have h := (act_unique _ _ (F.map (t T).op s)).unique
      (((key f).symm.trans hff).trans (key f')) rfl
    have h' : f.left ≫ pullback.snd (j ≫ q) G.hom = f'.left ≫ pullback.snd (j ≫ q) G.hom :=
      congrArg (fun k => k.left) h
    ext
    exact pullback.hom_ext ((Over.w f).trans (Over.w f').symm) h'
  · intro v
    obtain ⟨g, hg, -⟩ := act_unique ((Over.map j).obj T) v (F.map (t T).op s)
    have hw : T.hom ≫ j ≫ q = g.left ≫ G.hom := (Category.assoc _ _ _).symm.trans (Over.w g).symm
    refine ⟨Over.homMk (pullback.lift T.hom g.left hw) (pullback.lift_fst _ _ _), ?_⟩
    refine (key _).trans (Eq.trans ?_ hg)
    refine congrArg (fun k => act _ k _) ?_
    ext
    exact pullback.lift_snd _ _ _

/-- A Zariski sheaf on the schemes over `S` on which the points of a scheme affine over `B` act
simply transitively and naturally, and which has sections near every point of `S`, is represented
by a scheme affine over `S`. -/
theorem exists_isAffineHom_representableBy_of_simplyTransitive [IsAffineHom G.hom]
    (hF : Presieve.IsSheaf (zariskiTopology.over S) F)
    (act_map : ∀ {T T' : Over S} (a : T' ⟶ T) (g : Over.mk (T.hom ≫ q) ⟶ G) (v : F.obj (op T)),
      F.map a.op (act T g v) =
        act T' ((Over.homMk a.left (by simp) : Over.mk (T'.hom ≫ q) ⟶ Over.mk (T.hom ≫ q)) ≫ g)
          (F.map a.op v))
    (act_unique : ∀ (T : Over S) (v v' : F.obj (op T)), ∃! g, act T g v' = v)
    (loc : ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ Nonempty (F.obj (op (Over.mk V.ι)))) :
    ∃ X : Over S, IsAffineHom X.hom ∧ Nonempty (F.RepresentableBy X) := by
  choose V hV s using loc
  have hc : TopologicalSpace.IsOpenCover V :=
    TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun x _ =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hV x⟩)
  let 𝒰 := S.openCoverOfIsOpenCover V hc
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _ instHasAffinePropertyIsAffineHomIsAffine
  exact Scheme.OpenCover.exists_hom_mem_nonempty_representableBy 𝒰 hF
    (Y := fun x => Over.mk (pullback.fst ((V x).ι ≫ q) G.hom))
    (fun x => (nonempty_representableBy_of_section q G F act act_map act_unique (V x).ι
      (s x).some).some) @IsAffineHom
    (fun x => (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback
      (IsPullback.of_hasPullback ((V x).ι ≫ q) G.hom).flip inferInstance)

end HodgeAtoms.Stack
