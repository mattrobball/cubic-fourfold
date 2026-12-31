module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.tautological_conormal_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_square_zero_and_linE
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "pback" => Scheme.Modules.pullback
set_option backward.isDefEq.respectTransparency false in
theorem projectiveCompletion_equivariant_conormal {Base : Scheme.{0}}
    {G : Over Base} [GrpObj G] [Flat G.hom]
    {Z D : Over Base} [ModObj G D]
    (C : FiniteLocallyFreeSheaf Z.left)
    (hE : Scheme.Modules.isFiniteLocallyFree Z.left ((ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules))
    (eHat : D.left ≅ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z.left)).obj : Z.left.Modules))
    (s : Z ⟶ D) [IsClosedImmersion s.left]
    (hsθ : s.left ≫ eHat.hom ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z.left)).obj : Z.left.Modules) = 𝟙 Z.left)
    (hN0 : (pback (s.left ≫ eHat.hom)).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z.left) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z.left)).obj : Z.left.Modules))).map biprod.fst) = 0)
    (hOiso : IsIso ((pback (s.left ≫ eHat.hom)).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z.left) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z.left)).obj : Z.left.Modules))).map biprod.snd))) :
    let Eflf : FiniteLocallyFreeSheaf Z.left := ⟨(ihom C.obj).obj (𝟙_ Z.left.Modules) ⊞ 𝟙_ Z.left.Modules, hE⟩
    let V := Stack.dualQuasicoherent Eflf
    let p := Scheme.Modules.projectiveBundleπ (V.obj : Z.left.Modules)
    let θ := eHat.hom ≫ p
    let tline := Stack.schemeTautologicalLine V
    let B := (InvertibleSheaf.pullback eHat.hom).obj tline
    let inclusion : B.obj ⟶ (pback θ).obj Eflf.obj :=
      eqToHom (InvertibleSheaf.pullback_obj_obj eHat.hom tline) ≫
        (pback eHat.hom).map (Stack.schemeTautologicalIncl Eflf) ≫
        (Scheme.Modules.pullbackComp eHat.hom p).hom.app Eflf.obj
    let a := (ModObj.smul (M := G) (X := D)).left
    let b := (snd G D).left
    let N := (ihom C.obj).obj (𝟙_ Z.left.Modules)
    let O := 𝟙_ Z.left.Modules
    letI : ModObj G Z := ModObj.trivialAction G Z
    ∀ [IsModHom G s] (hbase : a ≫ θ = b ≫ θ)
      (linB : (pback a).obj B.obj ⟶ (pback b).obj B.obj)
      (linE : (pback a).obj ((pback θ).obj Eflf.obj) ⟶ (pback b).obj ((pback θ).obj Eflf.obj))
      (w : Γ(G.left, ⊤)),
      let compare (F : Z.left.Modules) :=
        (pullbackComp a θ).hom.app F ≫ (pullbackCongr hbase).hom.app F ≫
          (pullbackComp b θ).inv.app F
      let jN := (pback θ).map (biprod.inl : N ⟶ N ⊞ O)
      let jO := (pback θ).map (biprod.inr : O ⟶ N ⊞ O)
      (pback a).map inclusion ≫ linE = linB ≫ (pback b).map inclusion →
      (pback a).map jN ≫ linE = compare N ≫ (pback b).map jN →
      (pback a).map jO ≫ linE = compare O ≫
        globalSectionsSmul _ ((fst G D).left.appTop w) ≫ (pback b).map jO →
      have hsG : (s.left ≫ eHat.hom) ≫ p = 𝟙 Z.left := by rw [Category.assoc]; exact hsθ
      let q := (snd G Z).left
      ∃ e : (s.left ≫ eHat.hom).conormal.obj ≅ s.left.conormal.obj,
        let ψ := projectiveCompletionZeroConormalMap C hE (s.left ≫ eHat.hom) hsG hN0 hOiso ≫ e.hom
        (pback q).map ψ ≫ (equivariantConormalPullbackIso (G := G) s).hom =
          globalSectionsSmul ((pback q).obj C.obj) ((fst G Z).left.appTop w) ≫ (pback q).map ψ := by
  intro Eflf V p θ tline B inclusion a b N O
  let : ModObj G Z := ModObj.trivialAction G Z
  intro hs hbase linB linE w compare jN jO hi hn ho hsG q
  obtain ⟨_, hO, e, φ, hφ, hψ⟩ :=
    projectiveCompletion_transport_conormal C hE eHat s.left hsθ hN0 hOiso
  have hproj := linE_proj_equivariance θ a b hbase N O B.obj inclusion linB linE
    ((fst G D).left.appTop w) hi hn ho
  have hw : (G ◁ s).left.appTop ((fst G D).left.appTop w) = (fst G Z).left.appTop w := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left]
    exact congrArg (fun f : G ⊗ Z ⟶ G => f.left.appTop w)
      (CartesianMonoidalCategory.whiskerLeft_fst G s)
  refine ⟨e, ?_⟩
  dsimp only
  rw [hψ]
  exact tautologicalConormal_weight_of_equivariance (G := G) s θ hsθ hbase C.obj B.obj
    (inclusion ≫ (pback θ).map biprod.fst) (inclusion ≫ (pback θ).map biprod.snd)
    hO linB _ _ hw hproj.1 hproj.2 φ hφ

end HodgeAtoms
